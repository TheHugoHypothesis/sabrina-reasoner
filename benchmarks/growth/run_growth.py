#!/usr/bin/env python3
"""Growth tests: fail when the work of an engine grows faster than expected.

Each family of `families.py` is run at a size and at a quarter of it, with one worker. From the two runs follow the
exponents `k` with which CPU time, peak memory and the time of each stage grow: work ~ size ** k. A family fails
when an exponent passes its limit, when the stage it is for did not run, or when the answer is not verified. Times
themselves have no limit, so the result does not depend on the machine.

What looks too steep must also be too steep from half the size to the full one, and a stage from the small size to
half the size as well. An engine that takes another route above some size makes one step there, which is not growth.

A second check runs every family with many workers: neither the run nor one of its stages may take longer than
with one worker.

A family that fails is measured again, alone and three times, before it counts as a failure.

Usage:
  python3 benchmarks/growth/run_growth.py [--family NAME] [--jobs N] [--bin PATH] [--json OUT]
"""

from __future__ import annotations

import argparse
import concurrent.futures as cf
import json
import math
import os
import subprocess
import sys
import tempfile
import threading
import time
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict, List

from families import FAMILIES, Family, document

REPO = Path(__file__).resolve().parents[2]
RATIO = 4
# Stages and memory below these are noise at the full size. The share of the run keeps the choice of stages the same
# on a fast and on a slow machine.
MIN_STAGE_MS = 50
MIN_STAGE_SHARE = 0.1
# A stage below this in the smaller run took another route there; the CPU time of the whole run still counts it.
MIN_SMALL_STAGE_MS = 5
MIN_MEMORY_MIB = 200
# A stage may grow a little faster than the limit of its family: it is measured in wall time, and is shorter.
STAGE_SLACK = 0.25


@dataclass
class Run:
    cpu: float = math.inf
    wall: float = math.inf
    mib: float = math.inf
    stages: Dict[str, float] = field(default_factory=dict)
    """Milliseconds by stage. One that runs more than once is left out: its runs may overlap in time."""
    error: str = ""

    def best(self, other: "Run") -> "Run":
        """The smaller of every measurement: noise only adds."""
        return Run(min(self.cpu, other.cpu), min(self.wall, other.wall), min(self.mib, other.mib),
                   {k: min(v, self.stages[k]) for k, v in other.stages.items() if k in self.stages}, self.error or other.error)


def run_once(binary: Path, family: Family, doc: Path, workers: int, timeout: float, must_run: bool = True) -> Run:
    cmd = [str(binary), *family.args, str(doc), "--workers", str(workers), "--trace"]
    if "--classify" in family.args and not family.full_output:
        cmd.append("--summary-only")
    env = dict(os.environ, LC_ALL="C")
    if workers == 1:
        env["LEAN_NUM_THREADS"] = "1"
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        t0 = time.monotonic()
        proc = subprocess.Popen(cmd, stdout=out, stderr=err, env=env)
        killer = threading.Timer(timeout, proc.kill)
        killer.start()
        _, status, usage = os.wait4(proc.pid, 0)
        wall = time.monotonic() - t0
        proc.returncode = os.waitstatus_to_exitcode(status)
        timed_out = not killer.is_alive()
        killer.cancel()
        out.seek(0)
        err.seek(0)
        stdout, stderr = out.read().decode(errors="replace"), err.read().decode(errors="replace")
    run = Run(usage.ru_utime + usage.ru_stime, wall, usage.ru_maxrss / (1024 * 1024 if sys.platform == "darwin" else 1024))
    events = [json.loads(line) for line in stderr.splitlines() if line.startswith("{")] if not timed_out else []
    count = Counter(e["trace"] for e in events)
    run.stages = {e["trace"]: e.get("ms", 0) for e in events if count[e["trace"]] == 1}
    if timed_out:
        run.error = f"no answer within {timeout:.0f} s"
    elif proc.returncode != 0:
        run.error = f"exit code {proc.returncode}: {(stdout or stderr)[-300:].strip()}"
    elif "--classify" in family.args and json.loads(stdout).get("lean_verified") is not True:
        run.error = "the answer is not verified"
    elif must_run and family.stage not in count:
        run.error = f"stage {family.stage} did not run"
    return run


def exponent(small: float, large: float, ratio: int = RATIO) -> float:
    return math.log(max(large, 1e-9) / max(small, 1e-9), ratio)


@dataclass
class Result:
    family: Family
    small: Run
    large: Run
    cpu: float
    memory: float
    stages: Dict[str, float]
    errors: List[str]


def measure_size(binary: Path, family: Family, size: int, tmp: Path, timeout: float, repeats: int) -> Run:
    doc = tmp / f"{family.name}-{size}.ofn"
    doc.write_text(document(family, size))
    run = Run()
    for i in range(repeats):
        again = run_once(binary, family, doc, 1, timeout, must_run=size == family.size)
        run = run.best(again) if i else again
        if run.error:
            run.error = f"size {size}: {run.error}"
            break
    return run


def steep(family: Family, small: Run, large: Run, stages: List[str], ratio: int) -> Dict[str, str]:
    """What grows faster than `family` allows from `small` to `large`, with a message for each."""
    found = {}
    cpu = exponent(small.cpu, large.cpu, ratio)
    if cpu > family.limit:
        found["CPU time"] = f"CPU time grows like n^{cpu:.2f}"
    if family.known_steep:
        return found
    if large.mib >= MIN_MEMORY_MIB and (k := exponent(small.mib, large.mib, ratio)) > family.limit:
        found["memory"] = f"memory grows like n^{k:.2f}"
    for s in stages:
        if s in small.stages and (k := exponent(small.stages[s], large.stages[s], ratio)) > family.limit + STAGE_SLACK:
            found[s] = f"stage {s} grows like n^{k:.2f} ({large.stages[s]:.0f} ms)"
    return found


def grows_at_once(family: Family, small: Run, half: Run, stage: str) -> bool:
    """Whether `stage` already grows too fast from the small size to half the size. One that is flat there and long at
    the full size got its work from another stage (`tree-merges`: the classes that the shared model leaves open)."""
    return stage not in half.stages or exponent(small.stages[stage], half.stages[stage], RATIO // 2) > family.limit


def measure(binary: Path, family: Family, tmp: Path, timeout: float, repeats: int) -> Result:
    small = measure_size(binary, family, family.size // RATIO, tmp, timeout, repeats)
    large = small if small.error else measure_size(binary, family, family.size, tmp, timeout, repeats)
    if large.error:
        return Result(family, small, large, math.nan, math.nan, {}, [large.error])
    stages = [s for s, ms in large.stages.items() if ms >= max(MIN_STAGE_MS, MIN_STAGE_SHARE * 1000 * large.wall)
              and small.stages.get(s, 0) >= MIN_SMALL_STAGE_MS]
    errors = steep(family, small, large, stages, RATIO)
    if errors:
        half = measure_size(binary, family, family.size // 2, tmp, timeout, repeats)
        if half.error:
            errors["half"] = half.error
        else:
            still = steep(family, half, large, stages, 2)
            errors = {what: message for what, message in errors.items()
                      if what in still and (what not in stages or grows_at_once(family, small, half, what))}
    return Result(family, small, large, exponent(small.cpu, large.cpu),
                  exponent(small.mib, large.mib) if large.mib >= MIN_MEMORY_MIB else 0.0,
                  {s: exponent(small.stages[s], large.stages[s]) for s in stages}, list(errors.values()))


def slower_with_many(one: Run, many: Run) -> List[str]:
    # A stage that took no time with one worker is skipped: a neighbour did its work there.
    slow = [f"{s} ({ms:.0f} ms, with one worker {one.stages[s]:.0f} ms)" for s, ms in many.stages.items()
            if ms >= 150 and one.stages.get(s, 0) >= 50 and ms > 1.5 * one.stages[s] + 50]
    if many.wall > 1.2 * one.wall + 0.1:
        slow.append(f"the whole run ({many.wall:.2f} s, with one worker {one.wall:.2f} s)")
    return slow


def check_workers(binary: Path, family: Family, tmp: Path, timeout: float, workers: int) -> List[str]:
    """What takes longer with many workers than with one, in the best of up to three runs of each."""
    doc = tmp / f"{family.name}-{family.size}.ofn"
    one, many, slow = Run(), Run(), []
    for i in range(3):
        a, b = run_once(binary, family, doc, 1, timeout), run_once(binary, family, doc, workers, timeout)
        if a.error or b.error:
            return [a.error or f"with {workers} workers: {b.error}"]
        one, many = (a, b) if i == 0 else (one.best(a), many.best(b))
        slow = slower_with_many(one, many)
        if not slow:
            return []
    return [f"slower with {workers} workers: {s}" for s in slow]


def report(r: Result) -> str:
    if math.isnan(r.cpu):
        return f"  FAIL  {r.family.name:24s} {r.errors[0]}"
    worst = max(r.stages.items(), key=lambda kv: kv[1], default=("-", 0.0))
    return (f"  {'FAIL' if r.errors else 'PASS'}  {r.family.name:24s} n={r.family.size:<6d} {r.small.cpu:6.2f} -> "
            f"{r.large.cpu:6.2f} s   CPU n^{r.cpu:4.2f} (limit {r.family.limit:.2f})   memory n^{r.memory:4.2f}   "
            f"steepest stage {worst[0]} n^{worst[1]:.2f}" + ("   known steep" if r.family.known_steep else "") + "".join(f"\n          {e}" for e in r.errors))


def main() -> int:
    ap = argparse.ArgumentParser(description="SABRINA growth tests")
    ap.add_argument("--bin", type=Path, default=REPO / ".lake/build/bin/sabrina-query")
    ap.add_argument("--family", action="append", help="only these families")
    ap.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 1) // 4), help="families measured at once")
    ap.add_argument("--workers", type=int, default=min(16, os.cpu_count() or 1), help="for the check with many workers")
    ap.add_argument("--timeout", type=float, default=60.0)
    ap.add_argument("--json", type=Path, help="write the measurements here")
    args = ap.parse_args()
    if not args.bin.exists():
        print(f"ERROR: {args.bin} not found; run `lake build sabrina-query` first.", file=sys.stderr)
        return 2
    known = {f.name for f in FAMILIES}
    if unknown := set(args.family or []) - known:
        ap.error(f"unknown family {', '.join(sorted(unknown))} (known: {', '.join(sorted(known))})")
    families = [f for f in FAMILIES if not args.family or f.name in args.family]
    t0 = time.monotonic()
    failed = 0
    with tempfile.TemporaryDirectory(prefix="growth-") as d:
        tmp = Path(d)
        with cf.ThreadPoolExecutor(args.jobs) as pool:
            results = list(pool.map(lambda f: measure(args.bin, f, tmp, args.timeout, 1), families))
        for i, r in enumerate(results):
            if r.errors:
                r = results[i] = measure(args.bin, r.family, tmp, args.timeout, 3)
            if not r.errors and args.workers > 1:
                r.errors += check_workers(args.bin, r.family, tmp, args.timeout, args.workers)
            print(report(r), flush=True)
            failed += bool(r.errors)
    if args.json:
        args.json.write_text(json.dumps([{
            "family": r.family.name, "size": r.family.size, "limit": r.family.limit, "cpu_exponent": r.cpu,
            "memory_exponent": r.memory, "stage_exponents": r.stages, "cpu_s": [r.small.cpu, r.large.cpu],
            "peak_mib": [r.small.mib, r.large.mib], "errors": r.errors} for r in results], indent=2) + "\n")
    print(f"\nGrowth tests: {len(families) - failed}/{len(families)} passed in {time.monotonic() - t0:.0f} s.")
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
