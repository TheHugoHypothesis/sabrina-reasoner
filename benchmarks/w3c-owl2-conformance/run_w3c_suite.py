#!/usr/bin/env python3
"""Run SABRINA on the official W3C OWL 2 conformance test cases.

Selects the approved test cases of species DL under the direct semantics (350 runs: 169
consistency, 97 inconsistency, 75 positive entailment, 9 negative entailment) from the
W3C export (see `w3c_suite.py`) and runs `sabrina-query` once per run and premise syntax
(Functional-Style Syntax and RDF/XML, where the test gives them). Entailment runs send the
conclusion (or non-conclusion) ontology as the query; SABRINA decides it group by group
(`ConclusionEntailment.entails_iff_groups`).

Outcomes follow OWL 2 Conformance §2.2: an answer that contradicts the test is *wrong*;
UNSUPPORTED or UNKNOWN is *declined*; no answer within the time limit is a *timeout*; no
JSON is a *crash*. A positive entailment test passes when the premise is reported
inconsistent (it entails everything); a negative one does not.

Each process is pinned to one CPU core (`taskset`), with a 60 s limit by default.

    python3 run_w3c_suite.py [--timeout 60] [--jobs 16] [--strict] [--out results.json]
                             [--only SUBSTRING] [--suite path/to/all.rdf]

Exits 1 if any answer is wrong, 0 otherwise.
"""

from __future__ import annotations

import argparse
import collections
import concurrent.futures as cf
import json
import os
import queue
import shutil
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional

sys.path.insert(0, str(Path(__file__).resolve().parent))
import w3c_suite  # noqa: E402

REPO_ROOT = Path(__file__).resolve().parents[2]
QUERY_BIN = REPO_ROOT / ".lake" / "build" / "bin" / "sabrina-query"

EXPECTED = {
    "consistency": {"consistent"},
    "inconsistency": {"inconsistent"},
    "positive-entailment": {"entailed", "inconsistent"},
    "negative-entailment": {"not-entailed"},
}

ANSWER_OF_VERDICT = {
    "SATISFIABLE": "consistent",
    "INCONSISTENT_ONTOLOGY": "inconsistent",
    "ENTAILED": "entailed",
    "SENTENCE_INDEPENDENT": "not-entailed",
    "REFUTED": "not-entailed",
    "NOT_ENTAILED": "not-entailed",
}

SYNTAXES = ("fss", "rdfxml")


def build_payload(run: w3c_suite.Run, syntax: str) -> Optional[List[Any]]:
    premise = run.case.docs.get("premise", {}).get(syntax)
    if premise is None:
        return None
    payload: List[Any] = ["sabrina-ofn-query-v1", run.case.identifier or "w3c", premise]
    if run.kind in ("positive-entailment", "negative-entailment"):
        role = "conclusion" if run.kind == "positive-entailment" else "nonconclusion"
        docs = run.case.docs.get(role, {})
        concl = docs.get(syntax) or next(iter(docs.values()), None)
        if concl is None:
            return None
        payload.append(concl)
    if run.case.imports:
        payload.append(dict(run.case.imports))
    return payload


def classify(kind: str, rc: Optional[int], out: str, timed_out: bool) -> Dict[str, Any]:
    if timed_out:
        return {"outcome": "timeout"}
    try:
        res = json.loads(out)
    except (json.JSONDecodeError, ValueError):
        return {"outcome": "crash", "rc": rc, "stdout": out[:300]}
    verdict = res.get("verdict")
    answer = ANSWER_OF_VERDICT.get(verdict)
    if kind in ("consistency", "inconsistency") and answer not in ("consistent", "inconsistent"):
        answer = None
    rec: Dict[str, Any] = {
        "verdict": verdict,
        "lean_verified": bool(res.get("lean_verified", False)),
        "decision_basis": res.get("decision_basis"),
    }
    if res.get("reason"):
        rec["reason"] = str(res["reason"])[:300]
    if answer is None:
        rec["outcome"] = "declined"
    elif answer in EXPECTED[kind]:
        rec["outcome"] = "pass"
    else:
        rec["outcome"] = "wrong"
    return rec


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--timeout", type=float, default=60.0)
    ap.add_argument("--jobs", type=int, default=min(16, os.cpu_count() or 1))
    ap.add_argument("--strict", action="store_true", help="pass --strict-owl2dl")
    ap.add_argument("--out", type=Path, help="write per-run results as JSON")
    ap.add_argument("--only", help="run only tests whose identifier contains this string")
    ap.add_argument("--suite", type=Path, help="path to the W3C all.rdf (downloaded if omitted)")
    args = ap.parse_args()

    if not QUERY_BIN.is_file():
        print(f"missing {QUERY_BIN}; run 'lake build' first", file=sys.stderr)
        return 2
    runs = w3c_suite.load_runs(args.suite)
    if args.only:
        runs = [r for r in runs if args.only in r.case.identifier]

    tasks = []
    for run in runs:
        for syntax in SYNTAXES:
            payload = build_payload(run, syntax)
            if payload is not None:
                tasks.append((run, syntax, payload))

    taskset = shutil.which("taskset")
    cores: "queue.Queue[int]" = queue.Queue()
    for c in range(args.jobs):
        cores.put(c % (os.cpu_count() or 1))

    def execute(task):
        run, syntax, payload = task
        core = cores.get()
        try:
            cmd = [str(QUERY_BIN)] + (["--strict-owl2dl"] if args.strict else [])
            if taskset:
                cmd = [taskset, "-c", str(core)] + cmd
            t0 = time.monotonic()
            try:
                proc = subprocess.run(cmd, input=json.dumps(payload), text=True,
                                      capture_output=True, timeout=args.timeout)
                rec = classify(run.kind, proc.returncode, proc.stdout, False)
            except subprocess.TimeoutExpired:
                rec = classify(run.kind, None, "", True)
            rec["seconds"] = round(time.monotonic() - t0, 3)
        finally:
            cores.put(core)
        rec.update({"test": run.case.identifier, "kind": run.kind, "syntax": syntax})
        return rec

    results: List[Dict[str, Any]] = []
    with cf.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for rec in pool.map(execute, tasks):
            results.append(rec)
            if rec["outcome"] != "pass":
                print(f"  {rec['outcome'].upper():8s} {rec['test']} [{rec['kind']}, {rec['syntax']}] "
                      f"verdict={rec.get('verdict')} {rec.get('reason', '')[:160]}", flush=True)

    # Per syntax.
    print("\nPer premise syntax (one run per test case and syntax):")
    print(f"  {'syntax':8s} {'runs':>5s} {'pass':>5s} {'wrong':>5s} {'declined':>8s} {'timeout':>7s} {'crash':>5s} {'verified':>8s}")
    for syntax in SYNTAXES:
        rs = [r for r in results if r["syntax"] == syntax]
        c = collections.Counter(r["outcome"] for r in rs)
        ver = sum(1 for r in rs if r["outcome"] == "pass" and r.get("lean_verified"))
        print(f"  {syntax:8s} {len(rs):5d} {c['pass']:5d} {c['wrong']:5d} {c['declined']:8d} "
              f"{c['timeout']:7d} {c['crash']:5d} {ver:8d}")

    # Per test run, over the syntaxes it is given in.
    by_run: Dict[tuple, List[Dict[str, Any]]] = collections.defaultdict(list)
    for r in results:
        by_run[(r["test"], r["kind"])].append(r)

    def combined(rs: List[Dict[str, Any]], mode: str) -> str:
        outs = [r["outcome"] for r in rs]
        if "wrong" in outs:
            return "wrong"
        if mode == "any":
            if "pass" in outs:
                return "pass"
        elif all(o == "pass" for o in outs):
            return "pass"
        for o in ("timeout", "crash", "declined"):
            if o in outs:
                return o
        return "declined"

    print(f"\nPer test run ({len(by_run)} runs: "
          + ", ".join(f"{n} {k}" for k, n in collections.Counter(k for _, k in by_run).items()) + "):")
    print(f"  {'mode':28s} {'pass':>5s} {'wrong':>5s} {'declined':>8s} {'timeout':>7s} {'crash':>5s} {'verified':>8s}")
    for mode, label in (("any", "passes in some syntax"), ("all", "passes in every syntax")):
        c = collections.Counter(combined(rs, mode) for rs in by_run.values())
        ver = sum(1 for rs in by_run.values() if combined(rs, mode) == "pass" and
                  all(r.get("lean_verified") for r in rs if r["outcome"] == "pass"))
        print(f"  {label:28s} {c['pass']:5d} {c['wrong']:5d} {c['declined']:8d} {c['timeout']:7d} "
              f"{c['crash']:5d} {ver:8d}")
    kinds = collections.defaultdict(collections.Counter)
    for (_, k), rs in by_run.items():
        kinds[k][combined(rs, "any")] += 1
    for k in ("consistency", "inconsistency", "positive-entailment", "negative-entailment"):
        c = kinds[k]
        print(f"    {k:26s} pass {c['pass']:3d} / {sum(c.values()):3d}  wrong {c['wrong']}  "
              f"declined {c['declined']}  timeout {c['timeout']}  crash {c['crash']}")

    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps({
            "suite": w3c_suite.SUITE_URL, "sha256": w3c_suite.SUITE_SHA256,
            "selection": "status Approved, species DL, semantics DIRECT",
            "timeout_s": args.timeout, "strict": args.strict, "one_core_per_run": bool(taskset),
            "results": results}, indent=1))
        print(f"\nwrote {args.out}")

    wrong = sum(1 for r in results if r["outcome"] == "wrong")
    return 1 if wrong else 0


if __name__ == "__main__":
    sys.exit(main())
