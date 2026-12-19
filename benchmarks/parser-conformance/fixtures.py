#!/usr/bin/env python3
"""Parser regression fixtures: documents with their expected parse, read by both readers.

Every `NAME.ofn|ttl|rdf` in packages/sabrina/tests/data/parser has a `NAME.<ext>.expected`:
the canonical parse (`sabrina-dev parse --annotations`), which both readers must print,
and for Turtle and RDF/XML, after a `--- graph` line, the RDF graph as N-Triples
(`sabrina-dev graph`), sorted. An expected file starting with `ERROR` means both readers must
reject the document. Each fixture records a bug found by the parser assurance phases; a
minimized failure from `roundtrip.py` or `fuzz.py` is added here once fixed.

Every fixture must also parse within `--mem-mib` of resident memory with both readers: a
document that uses a long prefix many times needed a copy of the prefix per use.

Stress fixtures: every scaling family of `fuzz.py`, built at about `--stress-bytes`, must parse
with both readers within `--stress-timeout` seconds. All parse in about a second; the quadratic
cases fixed in phase 4 took minutes to hours at these sizes.

    python3 benchmarks/parser-conformance/fixtures.py
    python3 benchmarks/parser-conformance/fixtures.py --update   # rewrite the expected files
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import List, Optional, Tuple

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
DEV_BIN = REPO / ".lake" / "build" / "bin" / "sabrina-dev"
DATA = REPO / "packages" / "sabrina" / "tests" / "data" / "parser"
FMT = {".ofn": "ofn", ".ttl": "turtle", ".rdf": "rdfxml"}
sys.path.insert(0, str(HERE))


def dev(args: List[str], timeout: float) -> Tuple[int, str, str, float]:
    env = dict(os.environ, LEAN_ABORT_ON_PANIC="1")
    t0 = time.monotonic()
    try:
        p = subprocess.run([str(DEV_BIN)] + args, capture_output=True, timeout=timeout, env=env)
        return p.returncode, p.stdout.decode("utf-8", "replace"), p.stderr.decode("utf-8", "replace"), time.monotonic() - t0
    except subprocess.TimeoutExpired:
        return -1, "", "timeout", time.monotonic() - t0


def parse_out(path: Path, fmt: str, reader: str, timeout: float) -> Tuple[str, Optional[str]]:
    """The canonical parse, or ("ERROR ...", None); a crash or timeout is returned as a problem."""
    args = ["parse", str(path), "--reader", reader, "--annotations"] + (["--format", fmt] if reader == "reference" else [])
    code, out, err, _ = dev(args, timeout)
    if code not in (0, 1) or "PANIC" in err:
        return "", f"{reader} reader: crash, panic or timeout (exit {code}): {err.strip()[:200]}"
    # The reference reader also lists imports, which the fast reader resolves instead.
    return "\n".join(l for l in out.splitlines() if not l.startswith("import ")) + "\n", None


def expected_of(path: Path, timeout: float, mem_mib: float = 256) -> Tuple[str, List[str]]:
    import fuzz
    fmt = FMT[path.suffix]
    problems = []
    for reader in ("fast", "reference"):
        r = fuzz.run_parse(path, fmt, reader, timeout, mem_mib)
        if r.kind == "memory":
            problems.append(f"{reader} reader: over {mem_mib:.0f} MiB of memory")
    fast, p1 = parse_out(path, fmt, "fast", timeout)
    ref, p2 = parse_out(path, fmt, "reference", timeout)
    problems += [p for p in (p1, p2) if p]
    text = fast
    if fast.startswith("ERROR"):
        if not ref.startswith("ERROR"):
            problems.append("the fast reader rejects the document, the reference reader reads it")
        return fast.splitlines()[0] + "\n", problems
    if ref != fast:
        problems.append("the readers disagree:\n" + diff(fast, ref))
    if fmt != "ofn":
        code, out, err, _ = dev(["graph", str(path), "--format", fmt], timeout)
        if code != 0:
            problems.append(f"sabrina-dev graph: exit {code}: {(out + err).strip()[:200]}")
        text += "--- graph\n" + "".join(sorted(l + "\n" for l in out.splitlines() if l))
    return text, problems


def diff(want: str, got: str, n: int = 4) -> str:
    a, b = set(want.splitlines()), set(got.splitlines())
    return f"  expected only: {sorted(a - b)[:n]}\n  got only: {sorted(b - a)[:n]}"


def check(path: Path, timeout: float, update: bool, mem_mib: float) -> Optional[str]:
    exp_path = path.with_name(path.name + ".expected")
    got, problems = expected_of(path, timeout, mem_mib)
    if update:
        if problems:
            return "not updated: " + "; ".join(problems)
        exp_path.write_text(got, encoding="utf-8")
        return None
    if problems:
        return "; ".join(problems)
    if not exp_path.exists():
        return f"no {exp_path.name}: run with --update after checking the output by hand"
    want = exp_path.read_text(encoding="utf-8")
    if want.startswith("ERROR"):
        return None if got.startswith("ERROR") else "expected a rejection, the document was read"
    if got.startswith("ERROR"):
        return f"expected a parse, got {got.strip()[:200]}"
    return None if got == want else "output differs from the expected file:\n" + diff(want, got)


def stress(fam, timeout: float, size: int, tmp: Path) -> Optional[str]:
    import fuzz
    name, fmt, n, cap, build = fam
    data = build(n)
    while len(data) < size and n < cap:
        n *= 2
        data = build(n)
    path = tmp / f"stress-{name}.{fuzz.EXT[fmt]}"
    path.write_bytes(data)
    for reader in ("fast", "reference"):
        args = ["parse", str(path), "--reader", reader] + (["--format", fmt] if reader == "reference" else [])
        code, out, err, secs = dev(args, timeout)
        if code != 0:
            return f"{reader} reader, n={n} ({len(data) >> 10} KiB): exit {code} after {secs:.1f} s: {(out[:120] + err[:120]).strip()}"
    return None


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--update", action="store_true", help="write the expected files from the current output")
    ap.add_argument("--timeout", type=float, default=60.0)
    ap.add_argument("--mem-mib", type=float, default=256, help="resident memory limit per parse")
    ap.add_argument("--no-stress", action="store_true")
    ap.add_argument("--stress-bytes", type=int, default=4 << 20)
    ap.add_argument("--stress-timeout", type=float, default=30.0)
    ap.add_argument("--jobs", type=int, default=min(8, os.cpu_count() or 1))
    args = ap.parse_args()
    if not DEV_BIN.exists():
        raise SystemExit(f"{DEV_BIN} not found: run `lake build sabrina-dev`")
    files = sorted(p for p in DATA.iterdir() if p.suffix in FMT)
    bad = 0
    with cf.ThreadPoolExecutor(args.jobs) as ex:
        results = list(ex.map(lambda p: check(p, args.timeout, args.update, args.mem_mib), files))
    for p, r in zip(files, results):
        if r:
            bad += 1
            print(f"  FAIL {p.name}: {r}")
    print(f"parser fixtures: {len(files) - bad}/{len(files)} {'updated' if args.update else 'passed'}")
    if not args.no_stress and not args.update:
        import fuzz
        with tempfile.TemporaryDirectory(prefix="sabrina-stress-") as tmpd:
            # Two at a time: the time limit should not depend on the machine's load.
            with cf.ThreadPoolExecutor(2) as ex:
                res = list(ex.map(lambda f: stress(f, args.stress_timeout, args.stress_bytes, Path(tmpd)), fuzz.FAMILIES))
        sbad = [(f[0], r) for f, r in zip(fuzz.FAMILIES, res) if r]
        for name, r in sbad:
            print(f"  FAIL stress {name}: {r}")
        print(f"stress fixtures: {len(res) - len(sbad)}/{len(res)} parsed within {args.stress_timeout:.0f} s by both readers")
        bad += len(sbad)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
