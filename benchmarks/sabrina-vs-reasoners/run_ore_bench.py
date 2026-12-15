#!/usr/bin/env python3
"""ORE 2015 sample benchmark: SABRINA Coupled (`--classify`, 16 workers) vs Konclude 0.7.0 (`-w 16`).

Usage (from the repo root, after `lake build sabrina-query`):

    python3 benchmarks/sabrina-vs-reasoners/run_ore_bench.py OUT.json [N=60] [TIMEOUT=60]

Takes a deterministic, evenly spaced sample of N ontologies of at most 3 MB from the ORE 2015
corpus, runs both reasoners sequentially with a per-run timeout, and writes one JSON row per
ontology (also streamed to stdout). A summary table follows at the end: classified count,
verified count, and the SABRINA/Konclude time ratio (< 1 means SABRINA is faster).

Konclude: set `KONCLUDE_BIN_DIR` to the directory containing the `Konclude` binary (or put
`Konclude` on `PATH`). Set `ORE_CORPUS_DIR` to the directory of ORE 2015 `.ofn`/`.owl` files.
"""
import json
import os
import shutil
import statistics
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path.cwd()
ORE = Path(os.environ.get(
    "ORE_CORPUS_DIR",
    ROOT / "benchmarks/sabrina-vs-reasoners/corpora/formal-owl-corpus/ontologies/ore2015"))
_konc_which = shutil.which("Konclude")
KONC = Path(os.environ["KONCLUDE_BIN_DIR"]) if "KONCLUDE_BIN_DIR" in os.environ else (
    Path(_konc_which).resolve().parent if _konc_which else Path("."))
SAB = ROOT / ".lake/build/bin/sabrina-query"

out_path = Path(sys.argv[1])
n_sample = int(sys.argv[2]) if len(sys.argv) > 2 else 60
timeout = int(sys.argv[3]) if len(sys.argv) > 3 else 60
max_bytes = 3_000_000


def run_sabrina(f: Path):
    t0 = time.perf_counter()
    p = subprocess.run(
        ["timeout", "-k", "5", str(timeout), str(SAB), "--summary-only", "--workers", "16", "--classify", str(f)],
        capture_output=True, text=True)
    dt = time.perf_counter() - t0
    if p.returncode in (124, 137):
        return dt, "TIMEOUT", False
    try:
        d = json.loads(p.stdout)
        return dt, d.get("verdict", "ERR"), bool(d.get("lean_verified"))
    except Exception:
        return dt, "ERR", False


def run_konclude(f: Path):
    tmp = Path(f"/tmp/ore_bench_konc_{os.getpid()}.owl")
    t0 = time.perf_counter()
    p = subprocess.run(
        ["timeout", "-k", "5", str(timeout), "./Konclude", "classification", "-i", str(f), "-o", str(tmp), "-w", "16"],
        cwd=KONC, capture_output=True, text=True)
    dt = time.perf_counter() - t0
    ok = p.returncode == 0 and tmp.exists() and tmp.stat().st_size > 0
    if tmp.exists():
        tmp.unlink()
    return dt, ok


def main():
    files = sorted(p for p in ORE.iterdir() if p.stat().st_size <= max_bytes)
    step = max(1, len(files) // n_sample)
    sample = files[::step][:n_sample]
    rows = []
    for f in sample:
        st, verdict, verified = run_sabrina(f)
        kt, kok = run_konclude(f)
        row = dict(name=f.name, size=f.stat().st_size, sab_s=round(st, 3), verdict=verdict,
                   verified=verified, konc_s=round(kt, 3), konc_ok=kok,
                   ratio=round(st / kt, 2) if kok and kt > 0 else None)
        rows.append(row)
        print(json.dumps(row), flush=True)
        out_path.write_text(json.dumps(rows, indent=1))

    classified = [r for r in rows if r["verdict"] == "CLASSIFIED"]
    inconsistent = [r for r in rows if r["verdict"] == "INCONSISTENT_ONTOLOGY"]
    unsupported = [r for r in rows if r["verdict"] == "UNSUPPORTED"]
    timeouts = [r for r in rows if r["verdict"] == "TIMEOUT"]
    both = [r for r in classified if r["konc_ok"]]
    ratios = [r["ratio"] for r in both if r["ratio"] is not None]
    print("\n== Summary ==")
    print(f"ontologies run:          {len(rows)}")
    print(f"CLASSIFIED:              {len(classified)}")
    print(f"CLASSIFIED + verified:   {sum(r['verified'] for r in classified)}")
    print(f"INCONSISTENT (verified): {len(inconsistent)} ({sum(r['verified'] for r in inconsistent)})")
    print(f"UNSUPPORTED:             {len(unsupported)}")
    print(f"TIMEOUT:                 {len(timeouts)}")
    print(f"Konclude finished:       {sum(r['konc_ok'] for r in rows)}")
    print(f"both finished:           {len(both)}")
    if ratios:
        print(f"ratio median/mean/max:   {statistics.median(ratios):.2f} / {statistics.mean(ratios):.2f} / {max(ratios):.2f}")
        print(f"within 1.5x of Konclude: {sum(r <= 1.5 for r in ratios)}/{len(ratios)}")
        print(f"within 2.0x of Konclude: {sum(r <= 2.0 for r in ratios)}/{len(ratios)}")
        print(f"within 5.0x of Konclude: {sum(r <= 5.0 for r in ratios)}/{len(ratios)}")
        print(f"faster than Konclude:    {sum(r < 1.0 for r in ratios)}/{len(ratios)}")


if __name__ == "__main__":
    main()
