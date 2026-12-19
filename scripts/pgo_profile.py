#!/usr/bin/env python3
"""Write pgo/sabrina.profdata, the profile that `lake build -R -K release=true` optimizes with.

Steps:
  1. builds instrumented executables (`lake build -R -K pgo_generate=<runtime>`);
  2. runs them on a training set: a fixed sample of the ORE 2015 and OBO ontologies of the
     benchmark corpus (classification, realization, materialization), the W3C OWL 2 gate and the
     parser checks. The regression-gate canaries are left out, so the gate measures the gain on
     ontologies the profile has not seen;
  3. merges the counts into pgo/sabrina.profdata;
  4. rebuilds the default executables (`lake build -R`).

Lean's toolchain ships no profiling runtime, so this needs a system clang and llvm-profdata of
the toolchain's LLVM major version (`libclang_rt.profile.a`; on Fedora the `compiler-rt`
package). Run it on Linux before a release, and commit the profile. Functions changed since the
profile was written are compiled without it, as in the default build, so it goes stale slowly.

    python3 scripts/pgo_profile.py [--corpus-dir DIR] [--sample 60] [--jobs 4]
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
BIN = REPO / ".lake" / "build" / "bin"
OUT = REPO / "pgo" / "sabrina.profdata"
CORPUS = Path(os.environ.get("SABRINA_CORPUS_DIR",
                             REPO / "benchmarks/sabrina-vs-reasoners/corpora/formal-owl-corpus"))
OBO = ["cl-base.owl", "doid-base.owl", "zfa.owl", "bfo.owl", "envo-base.owl", "qudt-owl.ttl"]


def llvm_major(cmd: list[str]) -> int:
    out = subprocess.run(cmd + ["--version"], capture_output=True, text=True).stdout
    m = re.search(r"version (\d+)\.", out)
    return int(m.group(1)) if m else -1


def profile_runtime() -> Path:
    for clang in ("clang", *(f"clang-{v}" for v in range(30, 14, -1))):
        if not shutil.which(clang):
            continue
        d = subprocess.run([clang, "-print-runtime-dir"], capture_output=True, text=True).stdout.strip()
        for cand in (Path(d) / "libclang_rt.profile.a", Path(d) / "libclang_rt.profile-x86_64.a"):
            if cand.exists():
                return cand
    raise SystemExit("no libclang_rt.profile.a found: install a clang with compiler-rt "
                     "of the Lean toolchain's LLVM major version")


def lake(*args: str) -> None:
    print("+ lake", " ".join(args), flush=True)
    subprocess.run(["lake", *args], cwd=REPO, check=True)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--corpus-dir", type=Path, default=CORPUS)
    ap.add_argument("--sample", type=int, default=60, help="ORE 2015 ontologies to train on")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--timeout", type=float, default=25.0, help="seconds per training run")
    args = ap.parse_args()

    toolchain = Path(subprocess.run(["elan", "which", "lean"], capture_output=True, text=True,
                                    cwd=REPO).stdout.strip()).parents[1]
    want = llvm_major([str(toolchain / "bin" / "clang")])
    profdata = next((p for p in ("llvm-profdata", f"llvm-profdata-{want}") if shutil.which(p)), None)
    if profdata is None or llvm_major([profdata]) != want:
        raise SystemExit(f"need llvm-profdata of LLVM {want}")
    rt = profile_runtime()

    sys.path.insert(0, str(REPO / "scripts"))
    import regression_gate
    canaries = {Path(c["input"]).name for c in regression_gate.CANARIES}

    ore_dir = args.corpus_dir / "ontologies" / "ore2015"
    modern = args.corpus_dir / "ontologies" / "modern"
    ore = sorted(f for f in os.listdir(ore_dir)
                 if f not in canaries and (ore_dir / f).stat().st_size < 20_000_000) if ore_dir.is_dir() else []
    if not ore:
        raise SystemExit(f"no ORE 2015 ontologies under {ore_dir}: pass --corpus-dir")
    pick = random.Random(7).sample(ore, min(args.sample, len(ore)))
    jobs = [["--classify", str(ore_dir / f)] for f in pick]
    jobs += [["--classify", str(modern / m)] for m in OBO if (modern / m).exists()]
    jobs += [["--realize", str(ore_dir / f)] for f in pick[:10]]
    jobs += [["--materialize", str(ore_dir / f)] for f in pick[10:20]]

    lake("build", "-R", "-K", f"pgo_generate={rt}", "sabrina-query", "sabrina-session", "sabrina-dev")
    with tempfile.TemporaryDirectory(prefix="sabrina-pgo-") as raw:
        env = dict(os.environ, LLVM_PROFILE_FILE=f"{raw}/%p-%m.profraw")
        t0 = time.monotonic()

        def run(a: list[str]) -> None:
            try:
                subprocess.run([str(BIN / "sabrina-query"), *a, "--summary-only", "--workers", "4"],
                               capture_output=True, env=env, timeout=args.timeout)
            except subprocess.TimeoutExpired:
                pass  # a killed run writes no counts; the others suffice

        with cf.ThreadPoolExecutor(args.jobs) as ex:
            list(ex.map(run, jobs))
        for script in ("benchmarks/w3c-owl2-conformance/run_w3c_conformance.py",
                       "benchmarks/parser-conformance/fixtures.py",
                       "benchmarks/parser-conformance/rdf_tests.py"):
            subprocess.run([sys.executable, script], cwd=REPO, env=env, capture_output=True)
        raws = sorted(Path(raw).glob("*.profraw"))
        print(f"training: {len(jobs)} reasoner runs and 3 test suites, {len(raws)} profiles, "
              f"{time.monotonic() - t0:.0f} s", flush=True)
        OUT.parent.mkdir(exist_ok=True)
        subprocess.run([profdata, "merge", "--sparse", "-o", str(OUT), *map(str, raws)], check=True)
    print(f"wrote {OUT.relative_to(REPO)} ({OUT.stat().st_size >> 10} KiB)")
    lake("build", "-R")
    return 0


if __name__ == "__main__":
    sys.exit(main())
