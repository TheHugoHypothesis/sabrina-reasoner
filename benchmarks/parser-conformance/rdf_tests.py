#!/usr/bin/env python3
"""Run SABRINA's RDF readers on the W3C RDF 1.1 Turtle and RDF/XML test suites.

The suites come from the w3c/rdf-tests repository at a pinned commit, downloaded on first use,
checked against their SHA-256 and cached. Each test is run through `sabrina-dev graph` with the
test's own IRI as base, the way the suites assume:

- positive syntax tests must parse;
- negative syntax and negative evaluation tests must be rejected;
- evaluation tests must give the expected graph (N-Triples), equal up to blank-node renaming.
  Literals are compared exactly (lexical form, datatype, language tag): rdflib's literal
  normalization is off, so a reader that rewrites `"01"^^xsd:integer` is caught.

`sabrina-dev graph` builds the graph with the reference readers (`parseTurtle`, `parseRDFXML`).
The CLI reads RDF/XML with the streaming decoder instead, which maps to OWL without building a
graph; so for every RDF/XML test the streaming and the reference reader must also give the same
canonical ontology (`sabrina-dev parse --reader fast|reference`, suite `rdf-rdfxml-stream`).

Known failures are listed with a reason in `expected_failures.json`; any other failure, and
any listed test that now passes, makes the run fail.

    python3 rdf_tests.py [--suite turtle|rdfxml|all] [--jobs N] [--only SUBSTRING] [-v]
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import hashlib
import io
import json
import os
import subprocess
import sys
import tarfile
import urllib.request
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Tuple

import logging

import rdflib
from rdflib.compare import isomorphic

rdflib.NORMALIZE_LITERALS = False
logging.getLogger("rdflib").setLevel(logging.CRITICAL)

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
DEV_BIN = REPO_ROOT / ".lake" / "build" / "bin" / "sabrina-dev"
EXPECTED_FAILURES = HERE / "expected_failures.json"

COMMIT = "ab6f47a1c81b1259d579233ec8be4afd35842e33"
TARBALL_URL = f"https://codeload.github.com/w3c/rdf-tests/tar.gz/{COMMIT}"
TARBALL_SHA256 = "d03ba4e894e101cd1a3a42eeea5ef2b52ac690938ce99d8555ce0c45a66b54b2"

SUITES = {
    # name: (directory in the tarball, base IRI of the tests, sabrina-dev --format)
    "turtle": ("rdf/rdf11/rdf-turtle", "https://w3c.github.io/rdf-tests/rdf/rdf11/rdf-turtle/", "turtle"),
    "rdfxml": ("rdf/rdf11/rdf-xml", "https://w3c.github.io/rdf-tests/rdf/rdf11/rdf-xml/", "rdfxml"),
}

MF = rdflib.Namespace("http://www.w3.org/2001/sw/DataAccess/tests/test-manifest#")
RDFT = rdflib.Namespace("http://www.w3.org/ns/rdftest#")
POSITIVE_SYNTAX = {"TestTurtlePositiveSyntax", "TestXMLPositiveSyntax"}
NEGATIVE = {"TestTurtleNegativeSyntax", "TestTurtleNegativeEval", "TestXMLNegativeSyntax"}
EVAL = {"TestTurtleEval", "TestXMLEval"}


def cache_dir() -> Path:
    d = Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache")) / "sabrina" / f"rdf-tests-{COMMIT[:12]}"
    d.mkdir(parents=True, exist_ok=True)
    return d


def fetch_suites() -> Path:
    """The extracted rdf-tests tree, downloading and verifying the pinned tarball if needed."""
    root = cache_dir()
    done = root / ".extracted"
    if done.exists():
        return root
    with urllib.request.urlopen(TARBALL_URL, timeout=120) as resp:
        data = resp.read()
    digest = hashlib.sha256(data).hexdigest()
    if digest != TARBALL_SHA256:
        raise SystemExit(f"rdf-tests tarball: SHA-256 {digest}, expected {TARBALL_SHA256}")
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as tf:
        for m in tf.getmembers():
            parts = m.name.split("/", 1)
            if len(parts) < 2 or not parts[1].startswith("rdf/rdf11/"):
                continue
            if not (m.isfile() or m.isdir()) or ".." in Path(parts[1]).parts:
                continue
            m.name = parts[1]
            tf.extract(m, root, filter="data")
    done.touch()
    return root


@dataclass
class Test:
    suite: str
    name: str
    kind: str
    action: Path
    action_iri: str
    result: Optional[Path]


def load_tests(root: Path, suite: str) -> List[Test]:
    sub, base, _ = SUITES[suite]
    d = root / sub
    g = rdflib.Graph()
    g.parse(d / "manifest.ttl", format="turtle", publicID=base + "manifest.ttl")
    tests = []
    for t in g.subjects(MF.action, None):
        kinds = {str(k).rsplit("#", 1)[-1] for k in g.objects(t, rdflib.RDF.type)}
        kind = next((k for k in kinds if k in POSITIVE_SYNTAX | NEGATIVE | EVAL), None)
        if kind is None:
            continue
        approval = {str(a).rsplit("#", 1)[-1] for a in g.objects(t, RDFT.approval)}
        if approval and not approval & {"Approved", "Proposed"}:
            continue
        action = str(g.value(t, MF.action))
        result = g.value(t, MF.result)
        name = str(g.value(t, MF.name) or str(t).rsplit("#", 1)[-1])
        tests.append(Test(suite, name, kind, d / action[len(base):], action,
                          d / str(result)[len(base):] if result is not None else None))
    return sorted(tests, key=lambda t: t.name)


def run_graph(path: Path, fmt: str, base: str, timeout: float = 30.0) -> Tuple[int, str, str]:
    env = dict(os.environ, LEAN_ABORT_ON_PANIC="1")
    try:
        p = subprocess.run([str(DEV_BIN), "graph", str(path), "--format", fmt, "--base", base],
                           capture_output=True, text=True, timeout=timeout, env=env)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return -1, "", "timeout"


def check_stream(t: Test) -> Tuple[bool, str]:
    """The streaming RDF/XML decoder against the reference reader, on the canonical ontology."""
    env = dict(os.environ, LEAN_ABORT_ON_PANIC="1")
    outs = []
    for reader in ("fast", "reference"):
        args = [str(DEV_BIN), "parse", str(t.action), "--reader", reader, "--format", "rdfxml"]
        try:
            p = subprocess.run(args, capture_output=True, text=True, timeout=30, env=env)
        except subprocess.TimeoutExpired:
            return False, f"{reader}: timeout"
        if p.returncode not in (0, 1) or "PANIC" in p.stderr:
            return False, f"{reader}: crash or panic (exit {p.returncode}): {p.stderr.strip()[:200]}"
        outs.append((p.returncode, p.stdout))
    (c1, o1), (c2, o2) = outs
    if c1 != c2:
        return False, f"one reader rejected: fast {o1.strip()[:120] if c1 else 'ok'}; reference {o2.strip()[:120] if c2 else 'ok'}"
    if c1 == 1 or sorted(o1.splitlines()) == sorted(o2.splitlines()):
        return True, ""
    a, b = set(o1.splitlines()), set(o2.splitlines())
    return False, f"fast only {sorted(a - b)[:3]}; reference only {sorted(b - a)[:3]}"


def check(t: Test) -> Tuple[bool, str]:
    """(passed, detail)."""
    _, _, fmt = SUITES[t.suite]
    code, out, err = run_graph(t.action, fmt, t.action_iri)
    if code not in (0, 1):
        return False, f"crash or timeout (exit {code}): {err.strip()[:200]}"
    if "PANIC" in err:
        return False, f"panic: {err.strip()[:200]}"
    if t.kind in NEGATIVE:
        return (code == 1, "accepted an invalid document" if code == 0 else "")
    if code == 1:
        return False, "rejected: " + out.strip()[:200]
    if t.kind in POSITIVE_SYNTAX:
        return True, ""
    got = rdflib.Graph()
    try:
        got.parse(data=out, format="nt")
    except Exception as e:  # SABRINA printed something that is not N-Triples
        return False, f"output is not N-Triples: {e}"
    want = rdflib.Graph()
    want.parse(t.result, format="nt")
    if isomorphic(got, want):
        return True, ""
    extra = sorted(set(got) - set(want))[:3]
    missing = sorted(set(want) - set(got))[:3]
    return False, f"graph differs ({len(got)} vs {len(want)} triples); extra {extra} missing {missing}"


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--suite", choices=["turtle", "rdfxml", "all"], default="all")
    ap.add_argument("--jobs", type=int, default=min(16, os.cpu_count() or 1))
    ap.add_argument("--only")
    ap.add_argument("-v", "--verbose", action="store_true", help="print every failure's detail")
    args = ap.parse_args()
    if not DEV_BIN.exists():
        raise SystemExit(f"{DEV_BIN} not found: run `lake build sabrina-dev`")
    root = fetch_suites()
    expected: Dict[str, Dict[str, str]] = json.loads(EXPECTED_FAILURES.read_text()) if EXPECTED_FAILURES.exists() else {}
    suites = ["turtle", "rdfxml", "rdfxml-stream"] if args.suite == "all" else [args.suite]
    if args.suite == "rdfxml":
        suites.append("rdfxml-stream")
    bad = 0
    for suite in suites:
        source = suite.split("-")[0]
        tests = [t for t in load_tests(root, source) if not args.only or args.only in t.name]
        known = expected.get(f"rdf-{suite}", {})
        fn = check_stream if suite.endswith("-stream") else check
        with cf.ThreadPoolExecutor(args.jobs) as ex:
            results = list(ex.map(fn, tests))
        passed = sum(ok for ok, _ in results)
        new_fail = [(t, d) for t, (ok, d) in zip(tests, results) if not ok and t.name not in known]
        known_fail = [t for t, (ok, _) in zip(tests, results) if not ok and t.name in known]
        fixed = [t for t, (ok, _) in zip(tests, results) if ok and t.name in known]
        by_kind: Dict[str, List[int]] = {}
        for t, (ok, _) in zip(tests, results):
            k = by_kind.setdefault(t.kind, [0, 0])
            k[0] += ok
            k[1] += 1
        label = "rdfxml, streaming vs reference reader" if suite.endswith("-stream") else suite
        print(f"W3C RDF 1.1 {label}: {passed}/{len(tests)} passed, "
              f"{len(known_fail)} known failures, {len(new_fail)} new failures, {len(fixed)} fixed")
        for k, (p, n) in sorted(by_kind.items()):
            print(f"  {k:28} {p:4} / {n}")
        for t, d in new_fail:
            print(f"  NEW FAILURE {t.name} ({t.kind}): {d}")
        for t in fixed:
            print(f"  FIXED {t.name}: remove it from expected_failures.json")
        if args.verbose:
            for t, (ok, d) in zip(tests, results):
                if not ok and t.name in known:
                    print(f"  known {t.name}: {d}")
        bad += len(new_fail) + len(fixed)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
