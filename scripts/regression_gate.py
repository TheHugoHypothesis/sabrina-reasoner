#!/usr/bin/env python3
"""Fast structural regression gate for SABRINA classification.

Runs a curated set of 15 canary ontologies spanning every major structural regime
(cardinality+disjunctions, critical ABox/nominals+chains, OBO role-chain controls,
and large-saturation memory stress) in ~37 s (~17 s with --fast).

Enforces:
  1. Tight per-ontology timeout (no 60 s hangs)
  2. exit_code == 0 and lean_verified == True
  3. Exact semantic identity (verdict, class_count, unsatisfiable_count, subsumption_count)
  4. Wall-time and peak-RSS regression budgets against the pinned baseline

Usage:
  python3 scripts/regression_gate.py [--fast] [--workers 16] [--wall-factor 1.5] [--mem-factor 1.5]
"""

from __future__ import annotations

import argparse
import json
import os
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

# Pinned clean baseline (v5, 388/392 verified, 0 regressions).
CANARIES = [
    # Cardinality + disjunctions
    {"id": "ore_ont_6485",  "group": "card",    "input": "ontologies/ore2015/ore_ont_6485.ofn",  "wall_s": 0.03,  "peak_mib": 95.32,   "verdict": "CLASSIFIED", "class_count": 119,   "unsatisfiable_count": 0, "subsumption_count": 359},
    {"id": "ore_ont_6333",  "group": "card",    "input": "ontologies/ore2015/ore_ont_6333.ofn",  "wall_s": 2.58,  "peak_mib": 84.42,   "verdict": "CLASSIFIED", "class_count": 80,    "unsatisfiable_count": 0, "subsumption_count": 432},
    {"id": "ore_ont_1958",  "group": "card",    "input": "ontologies/ore2015/ore_ont_1958.ofn",  "wall_s": 0.09,  "peak_mib": 109.70,  "verdict": "CLASSIFIED", "class_count": 651,   "unsatisfiable_count": 0, "subsumption_count": 3447},
    {"id": "ore_ont_13545", "group": "card",    "input": "ontologies/ore2015/ore_ont_13545.ofn", "wall_s": 0.14,  "peak_mib": 120.37,  "verdict": "CLASSIFIED", "class_count": 1654,  "unsatisfiable_count": 0, "subsumption_count": 24152},
    {"id": "ore_ont_1707",  "group": "card",    "input": "ontologies/ore2015/ore_ont_1707.ofn",  "wall_s": 2.50,  "peak_mib": 442.14,  "verdict": "CLASSIFIED", "class_count": 1040,  "unsatisfiable_count": 0, "subsumption_count": 9390},
    # Critical ABox / nominals + chains
    {"id": "ore_ont_4961",  "group": "abox",    "input": "ontologies/ore2015/ore_ont_4961.ofn",  "wall_s": 0.81,  "peak_mib": 128.96,  "verdict": "CLASSIFIED", "class_count": 18,    "unsatisfiable_count": 0, "subsumption_count": 34},
    {"id": "ore_ont_15682", "group": "abox",    "input": "ontologies/ore2015/ore_ont_15682.ofn", "wall_s": 1.57,  "peak_mib": 106.08,  "verdict": "CLASSIFIED", "class_count": 177,   "unsatisfiable_count": 0, "subsumption_count": 702},
    {"id": "ore_ont_11477", "group": "abox",    "input": "ontologies/ore2015/ore_ont_11477.ofn", "wall_s": 0.52,  "peak_mib": 162.20,  "verdict": "CLASSIFIED", "class_count": 201,   "unsatisfiable_count": 0, "subsumption_count": 1025},
    {"id": "ore_ont_13859", "group": "abox",    "input": "ontologies/ore2015/ore_ont_13859.ofn", "wall_s": 0.64,  "peak_mib": 134.84,  "verdict": "CLASSIFIED", "class_count": 949,   "unsatisfiable_count": 0, "subsumption_count": 7213},
    # OBO role-chain controls
    {"id": "cl-base",       "group": "obo",     "input": "ontologies/modern/cl-base.owl",        "wall_s": 0.55,  "peak_mib": 169.34,  "verdict": "CLASSIFIED", "class_count": 5639,  "unsatisfiable_count": 0, "subsumption_count": 50796},
    {"id": "hp-base",       "group": "obo",     "input": "ontologies/modern/hp-base.owl",        "wall_s": 1.56,  "peak_mib": 258.56,  "verdict": "CLASSIFIED", "class_count": 22670, "unsatisfiable_count": 0, "subsumption_count": 226126},
    {"id": "sio",           "group": "obo",     "input": "sio.owl",                              "wall_s": 0.90,  "peak_mib": 227.08,  "verdict": "CLASSIFIED", "class_count": 1585,  "unsatisfiable_count": 0, "subsumption_count": 12073},
    {"id": "uberon-base",   "group": "obo",     "input": "ontologies/modern/uberon-base.owl",    "wall_s": 5.58,  "peak_mib": 738.51,  "verdict": "CLASSIFIED", "class_count": 17143, "unsatisfiable_count": 0, "subsumption_count": 168362},
    # Heavy scale / memory stress (skipped with --fast)
    {"id": "mondo-base",    "group": "heavy",   "input": "ontologies/modern/mondo-base.owl",     "wall_s": 6.46,  "peak_mib": 675.41,  "verdict": "CLASSIFIED", "class_count": 44390, "unsatisfiable_count": 0, "subsumption_count": 433296},
    {"id": "ore_ont_3133",  "group": "heavy",   "input": "ontologies/ore2015/ore_ont_3133.ofn",  "wall_s": 13.06, "peak_mib": 2007.30, "verdict": "CLASSIFIED", "class_count": 1012,  "unsatisfiable_count": 0, "subsumption_count": 2226},
]


def resolve_input(rel: str) -> Path | None:
    p = CORPUS / rel
    if p.exists():
        return p
    p2 = REPO / rel
    if p2.exists():
        return p2
    return None


def run_one(entry: dict, workers: int, wall_factor: float, mem_factor: float) -> tuple[bool, str]:
    path = resolve_input(entry["input"])
    if path is None:
        return True, f"  SKIP  {entry['id']:15s} (corpus file not present: {entry['input']})"

    base_w = entry["wall_s"]
    base_m = entry["peak_mib"]
    tmo = max(6.0, base_w * 2.5 + 2.0)
    max_wall = max(base_w * wall_factor + 0.5, base_w + 1.0)
    max_mem = max(base_m * mem_factor, base_m + 150.0)

    has_time = os.path.exists("/usr/bin/time")
    with tempfile.NamedTemporaryFile(delete=False) as tf:
        tf_path = tf.name

    try:
        cmd = [str(BIN), "--classify", str(path), "--summary-only", "--workers", str(workers)]
        if has_time:
            cmd = ["/usr/bin/time", "-f", "%e %M", "-o", tf_path] + cmd
        t0 = time.monotonic()
        try:
            proc = subprocess.run(cmd, capture_output=True, text=True, timeout=tmo)
        except subprocess.TimeoutExpired:
            return False, f"  FAIL  {entry['id']:15s} TIMEOUT (>{tmo:.1f}s; base {base_w:.2f}s)"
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

    errors: list[str] = []
    if proc.returncode != 0:
        errors.append(f"rc={proc.returncode}")
    try:
        j = json.loads(proc.stdout)
    except Exception:
        errors.append("invalid JSON")
        j = {}

    if j:
        if j.get("lean_verified") is not True:
            errors.append(f"lean_verified={j.get('lean_verified')}")
        if j.get("verdict") != entry["verdict"]:
            errors.append(f"verdict={j.get('verdict')}!={entry['verdict']}")
        s = j.get("classification_summary") or {}
        for field in ("class_count", "unsatisfiable_count", "subsumption_count"):
            if s.get(field) != entry[field]:
                errors.append(f"{field}={s.get(field)}!={entry[field]}")

    if wall_s > max_wall:
        errors.append(f"wall {wall_s:.2f}s > {max_wall:.2f}s (base {base_w:.2f}s)")
    if peak_mib > 0 and peak_mib > max_mem:
        errors.append(f"rss {peak_mib:.0f}MiB > {max_mem:.0f}MiB (base {base_m:.0f}MiB)")

    mem_str = f"{peak_mib:6.0f} MiB" if peak_mib > 0 else "     n/a"
    if errors:
        return False, f"  FAIL  {entry['id']:15s} {wall_s:6.2f}s (base {base_w:5.2f}s) {mem_str}  [{'; '.join(errors)}]"
    return True, f"  PASS  {entry['id']:15s} {wall_s:6.2f}s (base {base_w:5.2f}s) {mem_str}"


def main() -> int:
    ap = argparse.ArgumentParser(description="SABRINA structural regression gate")
    ap.add_argument("--fast", action="store_true", help="Skip heavy scale canaries (~17 s total)")
    ap.add_argument("--workers", type=int, default=16, help="Worker count (default: 16)")
    ap.add_argument("--wall-factor", type=float, default=1.5, help="Allowed wall-time multiplier (default: 1.5)")
    ap.add_argument("--mem-factor", type=float, default=1.5, help="Allowed peak-RSS multiplier (default: 1.5)")
    ap.add_argument("--corpus-dir", type=Path, default=None, help="External corpus root (overrides SABRINA_CORPUS_DIR)")
    args = ap.parse_args()

    global CORPUS
    if args.corpus_dir is not None:
        CORPUS = args.corpus_dir

    if not BIN.exists():
        print(f"ERROR: {BIN} not found; run `lake build sabrina-query` first.", file=sys.stderr)
        return 2

    selected = [c for c in CANARIES if not (args.fast and c["group"] == "heavy")]
    print(f"SABRINA Structural Regression Gate ({len(selected)} canaries, workers={args.workers}):")
    t_all = time.monotonic()
    failed = 0
    for entry in selected:
        ok, line = run_one(entry, args.workers, args.wall_factor, args.mem_factor)
        print(line, flush=True)
        if not ok:
            failed += 1

    dt = time.monotonic() - t_all
    passed = len(selected) - failed
    print(f"\nRegression Gate: {passed}/{len(selected)} passed in {dt:.1f}s.")
    return 0 if failed == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
