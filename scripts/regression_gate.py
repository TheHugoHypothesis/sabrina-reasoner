#!/usr/bin/env python3
"""Fast structural regression gate for SABRINA classification.

Runs a curated set of 18 canary ontologies spanning every major structural regime
(cardinality+disjunctions, critical ABox/nominals+chains, OBO role-chain controls,
large-saturation memory stress, and taxonomies with many superclasses, and models reused between classes) in ~37 s (~17 s with --fast).

Enforces:
  1. Tight per-ontology timeout (no 60 s hangs)
  2. exit_code == 0 and lean_verified == True
  3. Exact semantic identity (verdict, class_count, unsatisfiable_count, subsumption_count)
  4. Wall-time and peak-RSS regression budgets against scripts/regression_baselines.json

Usage:
  python3 scripts/regression_gate.py [--fast] [--workers 16] [--wall-factor 1.5] [--mem-factor 1.5]
  python3 scripts/regression_gate.py --update-baselines [--runs 3] [--workers 16] [--bin PATH]
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import os
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
CORPUS = Path(os.environ.get(
    "SABRINA_CORPUS_DIR",
    REPO / "benchmarks/sabrina-vs-reasoners/corpora/formal-owl-corpus",
))
BIN = REPO / ".lake/build/bin/sabrina-query"
BASELINES_PATH = Path(__file__).resolve().parent / "regression_baselines.json"
SEMANTIC_FIELDS = ("class_count", "unsatisfiable_count", "subsumption_count")


def load_baselines() -> tuple[dict, list[dict]]:
    data = json.loads(BASELINES_PATH.read_text())
    return data, data["canaries"]


_BASELINE_META, CANARIES = load_baselines()


def resolve_input(rel: str) -> Path | None:
    p = CORPUS / rel
    if p.exists():
        return p
    p2 = REPO / rel
    if p2.exists():
        return p2
    return None


def measure_one(path: Path, bin_path: Path, workers: int, timeout: float) -> tuple[bool, int, float, float, dict]:
    has_time = os.path.exists("/usr/bin/time")
    with tempfile.NamedTemporaryFile(delete=False) as tf:
        tf_path = tf.name

    env = os.environ.copy()
    env["LC_ALL"] = "C"

    try:
        cmd = [str(bin_path), "--classify", str(path), "--summary-only", "--workers", str(workers)]
        if has_time:
            cmd = ["/usr/bin/time", "-f", "%e %M", "-o", tf_path] + cmd
        t0 = time.monotonic()
        try:
            proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, env=env)
        except subprocess.TimeoutExpired:
            return True, 124, timeout, 0.0, {}
        wall_s = time.monotonic() - t0
        peak_mib = 0.0
        if has_time and os.path.exists(tf_path):
            parts = Path(tf_path).read_text().split()
            if len(parts) >= 2:
                try:
                    wall_s = float(parts[-2])
                    peak_mib = int(parts[-1]) / 1024.0
                except ValueError:
                    pass
    finally:
        if os.path.exists(tf_path):
            os.unlink(tf_path)

    try:
        j = json.loads(proc.stdout)
    except Exception:
        j = {}
    return False, proc.returncode, wall_s, peak_mib, j


def check_semantics(entry: dict, rc: int, j: dict) -> list[str]:
    errors: list[str] = []
    if rc != 0:
        errors.append(f"rc={rc}")
    if not j:
        errors.append("invalid JSON")
        return errors
    if j.get("lean_verified") is not True:
        errors.append(f"lean_verified={j.get('lean_verified')}")
    if j.get("verdict") != entry["verdict"]:
        errors.append(f"verdict={j.get('verdict')}!={entry['verdict']}")
    s = j.get("classification_summary") or {}
    for field in SEMANTIC_FIELDS:
        if s.get(field) != entry[field]:
            errors.append(f"{field}={s.get(field)}!={entry[field]}")
    return errors


def check_perf(entry: dict, wall_s: float, peak_mib: float, wall_factor: float, mem_factor: float) -> list[str]:
    base_w = entry["wall_s"]
    base_m = entry["peak_mib"]
    max_wall = max(base_w * wall_factor + 0.5, base_w + 1.0)
    max_mem = max(base_m * mem_factor, base_m + 150.0)
    errors: list[str] = []
    if wall_s > max_wall:
        errors.append(f"wall {wall_s:.2f}s > {max_wall:.2f}s (base {base_w:.2f}s)")
    if peak_mib > 0 and peak_mib > max_mem:
        errors.append(f"rss {peak_mib:.0f}MiB > {max_mem:.0f}MiB (base {base_m:.0f}MiB)")
    return errors


def run_one(entry: dict, bin_path: Path, workers: int, wall_factor: float, mem_factor: float) -> tuple[bool, str]:
    path = resolve_input(entry["input"])
    if path is None:
        return True, f"  SKIP  {entry['id']:15s} (corpus file not present: {entry['input']})"

    base_w = entry["wall_s"]
    tmo = max(6.0, base_w * 2.5 + 2.0)
    timed_out, rc, wall_s, peak_mib, j = measure_one(path, bin_path, workers, tmo)
    if timed_out:
        return False, f"  FAIL  {entry['id']:15s} TIMEOUT (>{tmo:.1f}s; base {base_w:.2f}s)"

    errors = check_semantics(entry, rc, j) + check_perf(entry, wall_s, peak_mib, wall_factor, mem_factor)
    mem_str = f"{peak_mib:6.0f} MiB" if peak_mib > 0 else "     n/a"
    if errors:
        return False, f"  FAIL  {entry['id']:15s} {wall_s:6.2f}s (base {base_w:5.2f}s) {mem_str}  [{'; '.join(errors)}]"
    return True, f"  PASS  {entry['id']:15s} {wall_s:6.2f}s (base {base_w:5.2f}s) {mem_str}"


def git_short_head() -> str:
    try:
        out = subprocess.check_output(["git", "rev-parse", "--short", "HEAD"], cwd=REPO, text=True)
        return out.strip()
    except Exception:
        return "unknown"


def update_baselines(meta: dict, entries: list[dict], bin_path: Path, workers: int, runs: int, timeout: float) -> int:
    print(f"Updating baselines ({len(entries)} canaries, workers={workers}, runs={runs}, timeout={timeout:.0f}s):")
    updated: list[dict] = []
    failed = 0
    for entry in entries:
        path = resolve_input(entry["input"])
        if path is None:
            print(f"  KEEP  {entry['id']:15s} (corpus file not present: {entry['input']})", flush=True)
            updated.append(dict(entry))
            continue

        walls: list[float] = []
        mems: list[float] = []
        errors: list[str] = []
        for _ in range(runs):
            timed_out, rc, wall_s, peak_mib, j = measure_one(path, bin_path, workers, timeout)
            if timed_out:
                errors = [f"TIMEOUT (>{timeout:.1f}s)"]
                break
            sem_err = check_semantics(entry, rc, j)
            if sem_err:
                errors = sem_err
                break
            walls.append(wall_s)
            if peak_mib > 0:
                mems.append(peak_mib)

        if errors:
            print(f"  FAIL  {entry['id']:15s} [{'; '.join(errors)}]", flush=True)
            failed += 1
            updated.append(dict(entry))
            continue

        new_w = round(statistics.median(walls), 2)
        new_m = round(statistics.median(mems), 2) if mems else entry["peak_mib"]
        dw_pct = ((new_w - entry["wall_s"]) / entry["wall_s"] * 100.0) if entry["wall_s"] > 0 else 0.0
        dm_pct = ((new_m - entry["peak_mib"]) / entry["peak_mib"] * 100.0) if entry["peak_mib"] > 0 else 0.0
        print(
            f"  UPD   {entry['id']:15s} wall {entry['wall_s']:5.2f}s -> {new_w:5.2f}s ({dw_pct:+5.1f}%)  "
            f"rss {entry['peak_mib']:6.1f} -> {new_m:6.1f} MiB ({dm_pct:+5.1f}%)",
            flush=True,
        )
        new_entry = dict(entry)
        new_entry["wall_s"] = new_w
        new_entry["peak_mib"] = new_m
        updated.append(new_entry)

    if failed:
        print(f"\nRefusing to write {BASELINES_PATH.name}: {failed} canary/canaries failed.")
        return 1

    payload = {
        "commit": git_short_head(),
        "date": dt.date.today().isoformat(),
        "workers": workers,
        "runs": runs,
        "canaries": updated,
    }
    text = json.dumps(payload, indent=2) + "\n"
    fd, tmp_name = tempfile.mkstemp(prefix=".baselines.", dir=BASELINES_PATH.parent)
    try:
        with os.fdopen(fd, "w") as f:
            f.write(text)
        os.replace(tmp_name, BASELINES_PATH)
    except Exception:
        if os.path.exists(tmp_name):
            os.unlink(tmp_name)
        raise

    print(f"\nWrote {BASELINES_PATH.relative_to(REPO)} ({len(updated)} entries, commit={payload['commit']}).")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="SABRINA structural regression gate")
    ap.add_argument("--fast", action="store_true", help="Skip heavy scale canaries (~17 s total)")
    ap.add_argument("--workers", type=int, default=16, help="Worker count (default: 16)")
    ap.add_argument("--wall-factor", type=float, default=1.5, help="Allowed wall-time multiplier (default: 1.5)")
    ap.add_argument("--mem-factor", type=float, default=1.5, help="Allowed peak-RSS multiplier (default: 1.5)")
    ap.add_argument("--corpus-dir", type=Path, default=None, help="External corpus root (overrides SABRINA_CORPUS_DIR)")
    ap.add_argument("--bin", type=Path, default=BIN, help="Path to sabrina-query binary")
    ap.add_argument("--update-baselines", action="store_true", help="Refresh wall_s/peak_mib in regression_baselines.json")
    ap.add_argument("--runs", type=int, default=3, help="Runs per canary for --update-baselines median (default: 3)")
    ap.add_argument("--timeout", type=float, default=60.0, help="Per-canary timeout for --update-baselines (default: 60)")
    args = ap.parse_args()

    global CORPUS
    if args.corpus_dir is not None:
        CORPUS = args.corpus_dir

    if not args.bin.exists():
        print(f"ERROR: {args.bin} not found; run `lake build sabrina-query` first.", file=sys.stderr)
        return 2

    meta, entries = load_baselines()
    if args.update_baselines:
        if args.runs < 1:
            ap.error("--runs must be >= 1")
        return update_baselines(meta, entries, args.bin, args.workers, args.runs, args.timeout)

    selected = [c for c in entries if not (args.fast and c["group"] == "heavy")]
    print(f"SABRINA Structural Regression Gate ({len(selected)} canaries, workers={args.workers}):")
    t_all = time.monotonic()
    failed = 0
    for entry in selected:
        ok, line = run_one(entry, args.bin, args.workers, args.wall_factor, args.mem_factor)
        print(line, flush=True)
        if not ok:
            failed += 1

    dt_s = time.monotonic() - t_all
    passed = len(selected) - failed
    print(f"\nRegression Gate: {passed}/{len(selected)} passed in {dt_s:.1f}s.")
    return 0 if failed == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
