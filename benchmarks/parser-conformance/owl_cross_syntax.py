#!/usr/bin/env python3
"""Compare SABRINA's readers on the documents of the W3C OWL 2 test suite.

Every test case of the W3C export (`w3c_suite.py`; all 489, not only the DL runs) gives its
premise, conclusion and non-conclusion ontologies in Functional-Style Syntax, RDF/XML or both.
Three checks, each on the parsed documents rather than on reasoning verdicts:

- `xsyntax`: where a document is given in both syntaxes, the two parses (with the reader the
  CLI uses) must have the same axioms, rules and declarations, up to what the RDF mapping may
  change without changing the meaning: anonymous individuals are compared by shape only (`_:x`
  and `_:genid1` both become `_:`); the arguments of symmetric axioms are sorted; n-ary
  disjointness and difference axioms are expanded into their pairs; and equivalences between
  named entities are compared as equivalence classes (`EquivalentClasses(a b c)` and the pairs
  `a ≡ b`, `b ≡ c` that RDF writes agree).
- `stream`: for every RDF/XML document, the streaming reader the CLI uses and the reference
  reader (`parseRDFXML` and `mapRDFGraph`) must give the same canonical document.
- `rdflib`: for every RDF/XML document, SABRINA's RDF graph must equal rdflib's, up to
  blank-node renaming. rdflib shares no code with SABRINA, so this is the independent check.
  `"x"` and `"x"^^xsd:string` are the same term (RDF 1.1), and XML literals are compared after
  exclusive canonicalization. Where rdflib itself returns a relative IRI (it mishandles some
  XML entities and relative `rdf:datatype` values), the document is counted as unchecked, not
  as a failure.

Known failures are listed with a reason in `expected_failures.json` (keys `owl-xsyntax`,
`owl-stream`, `owl-rdflib`; entries `identifier/role`); any other failure, and any listed
entry that now passes, makes the run fail.

    python3 owl_cross_syntax.py [--jobs N] [--only SUBSTRING] [--check xsyntax|stream|rdflib] [-v]
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import json
import logging
import os
import re
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path
from typing import Dict, List, Optional, Tuple

import rdflib
from rdflib.compare import isomorphic

rdflib.NORMALIZE_LITERALS = False
logging.getLogger("rdflib").setLevel(logging.CRITICAL)

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[1]
sys.path.insert(0, str(REPO_ROOT / "benchmarks" / "w3c-owl2-conformance"))
import w3c_suite  # noqa: E402

DEV_BIN = REPO_ROOT / ".lake" / "build" / "bin" / "sabrina-dev"
EXPECTED_FAILURES = HERE / "expected_failures.json"
BASE = "http://sabrina.invalid/w3c-owl2/"  # the same base for every reader
ANON = re.compile(r"_:[^\s()]+")


def dev(args: List[str], timeout: float = 60.0) -> Tuple[int, str, str]:
    env = dict(os.environ, LEAN_ABORT_ON_PANIC="1")
    try:
        p = subprocess.run([str(DEV_BIN)] + args, capture_output=True, text=True, timeout=timeout, env=env)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return -1, "", "timeout"


def broken(code: int, err: str) -> Optional[str]:
    if code not in (0, 1):
        return f"crash or timeout (exit {code}): {err.strip()[:200]}"
    if "PANIC" in err:
        return f"panic: {err.strip()[:200]}"
    return None


def lines(out: str, kinds: Tuple[str, ...]) -> Counter:
    return Counter(ANON.sub("_:", l) for l in out.splitlines() if l.startswith(kinds))


SYMMETRIC = {"DifferentIndividuals", "DisjointClasses", "DisjointObjectProperties",
             "DisjointDataProperties", "EquivalentClasses", "SameIndividual",
             "EquivalentObjectProperties", "EquivalentDataProperties"}
PAIRWISE = {"DifferentIndividuals", "DisjointClasses", "DisjointObjectProperties", "DisjointDataProperties"}
EQUIV = {"EquivalentClasses", "SameIndividual", "EquivalentObjectProperties", "EquivalentDataProperties"}


def split_args(s: str) -> List[str]:
    """Top-level arguments of an OFN argument list, respecting parentheses, <IRIs> and strings."""
    out, depth, cur, i = [], 0, [], 0
    while i < len(s):
        c = s[i]
        if c == '"':
            j = i + 1
            while j < len(s) and s[j] != '"':
                j += 2 if s[j] == "\\" else 1
            cur.append(s[i:j + 1]); i = j + 1; continue
        if c == "<" and depth >= 0:
            j = s.find(">", i)
            cur.append(s[i:j + 1]); i = j + 1; continue
        if c == "(":
            depth += 1
        elif c == ")":
            depth -= 1
        if c == " " and depth == 0:
            if cur:
                out.append("".join(cur)); cur = []
        else:
            cur.append(c)
        i += 1
    if cur:
        out.append("".join(cur))
    return out


def normalize(c: Counter) -> Counter:
    """Meaning-preserving normal form of axiom lines (see `xsyntax` above)."""
    out: Counter = Counter()
    parent: Dict[Tuple[str, str], Tuple[str, str]] = {}

    def find(x):
        while parent.get(x, x) != x:
            x = parent[x]
        return x

    for line, n in c.items():
        m = re.match(r"axiom (\w+)\((.*)\)$", line)
        if not m or m.group(1) not in SYMMETRIC:
            out[line] += n
            continue
        kind, args = m.group(1), sorted(set(split_args(m.group(2))))
        if kind in PAIRWISE:
            for i in range(len(args)):
                for j in range(i + 1, len(args)):
                    out[f"axiom {kind}({args[i]} {args[j]})"] = 1
        elif kind in EQUIV and all(a.startswith("<") for a in args):
            for a in args[1:]:
                ra, rb = find((kind, args[0])), find((kind, a))
                if ra != rb:
                    parent[ra] = rb
            for a in args:
                parent.setdefault((kind, a), (kind, a))
        else:
            out[f"axiom {kind}({' '.join(args)})"] = 1
    classes: Dict[Tuple[str, str], List[str]] = {}
    for (kind, a) in parent:
        classes.setdefault(find((kind, a)), []).append(a)
    for (kind, _), members in classes.items():
        if len(members) > 1:
            out[f"axiom {kind}({' '.join(sorted(members))})"] = 1
    return out


def diff(a: Counter, b: Counter, n: int = 3) -> str:
    only_a, only_b = list((a - b).elements())[:n], list((b - a).elements())[:n]
    return f"only in first {only_a}; only in second {only_b}"


def check_xsyntax(fss: Path, rdf: Path) -> Optional[str]:
    c1, o1, e1 = dev(["parse", str(fss), "--format", "ofn"])
    c2, o2, e2 = dev(["parse", str(rdf), "--format", "rdfxml", "--base", BASE])
    for c, e in ((c1, e1), (c2, e2)):
        if (b := broken(c, e)):
            return b
    if c1 != c2:
        return f"one syntax rejected: OFN {o1.strip()[:120] if c1 else 'ok'}; RDF/XML {o2.strip()[:120] if c2 else 'ok'}"
    if c1 == 1:
        return None
    kinds = ("axiom ", "rule ", "decl ")
    a, b = normalize(lines(o1, kinds)), normalize(lines(o2, kinds))
    return None if a == b else "OFN vs RDF/XML: " + diff(a, b)


def check_stream(rdf: Path) -> Optional[str]:
    c1, o1, e1 = dev(["parse", str(rdf), "--reader", "fast"])
    c2, o2, e2 = dev(["parse", str(rdf), "--reader", "reference", "--format", "rdfxml", "--base", BASE])
    for c, e in ((c1, e1), (c2, e2)):
        if (b := broken(c, e)):
            return b
    if c1 != c2:
        return f"one reader rejected: fast {o1.strip()[:120] if c1 else 'ok'}; reference {o2.strip()[:120] if c2 else 'ok'}"
    if c1 == 1:
        return None
    # The fast reader resolves the import closure (`resolveImportClosureAutoFast`), whose result
    # lists no imports, so only the reference reader prints `import` lines.
    a = lines(o1, ("",))
    b = Counter({k: v for k, v in lines(o2, ("",)).items() if not k.startswith("import ")})
    if a == b:
        return None
    return "fast vs reference: " + diff(a, b)


XSD_STRING = rdflib.URIRef("http://www.w3.org/2001/XMLSchema#string")
XML_LITERAL = rdflib.URIRef("http://www.w3.org/1999/02/22-rdf-syntax-ns#XMLLiteral")


def c14n(lex: str) -> str:
    import xml.etree.ElementTree as ET
    try:
        return ET.canonicalize(f"<w>{lex}</w>")
    except ET.ParseError:
        return lex


def norm_graph(g: rdflib.Graph) -> rdflib.Graph:
    out = rdflib.Graph()
    for s_, p_, o_ in g:
        if isinstance(o_, rdflib.Literal) and o_.datatype == XSD_STRING:
            o_ = rdflib.Literal(str(o_))
        elif isinstance(o_, rdflib.Literal) and o_.datatype == XML_LITERAL:
            o_ = rdflib.Literal(c14n(str(o_)), datatype=XML_LITERAL)
        out.add((s_, p_, o_))
    return out


def relative_iri(g: rdflib.Graph) -> bool:
    def rel(x):
        if isinstance(x, rdflib.Literal):
            return x.datatype is not None and ":" not in str(x.datatype)
        return isinstance(x, rdflib.URIRef) and ":" not in str(x)
    return any(rel(x) for t in g for x in t)


UNCHECKED = "unchecked"


def check_rdflib(rdf: Path) -> Optional[str]:
    code, out, err = dev(["graph", str(rdf), "--format", "rdfxml", "--base", BASE])
    if (b := broken(code, err)):
        return b
    want = rdflib.Graph()
    try:
        want.parse(rdf, format="xml", publicID=BASE)
    except Exception as e:
        return None if code == 1 else f"rdflib rejects it ({str(e)[:100]}), SABRINA accepts it"
    if code == 1:
        return "SABRINA rejects it, rdflib accepts it: " + out.strip()[:150]
    got = rdflib.Graph()
    try:
        got.parse(data=out, format="nt")
    except Exception as e:
        return f"output is not N-Triples: {e}"
    if relative_iri(want):
        return UNCHECKED
    got, want = norm_graph(got), norm_graph(want)
    if isomorphic(got, want):
        return None
    extra = sorted(set(got) - set(want))[:2]
    missing = sorted(set(want) - set(got))[:2]
    return f"graph differs ({len(got)} vs {len(want)} triples); SABRINA only {extra}; rdflib only {missing}"


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--jobs", type=int, default=min(16, os.cpu_count() or 1))
    ap.add_argument("--only")
    ap.add_argument("--check", choices=["xsyntax", "stream", "rdflib"], action="append")
    ap.add_argument("-v", "--verbose", action="store_true")
    args = ap.parse_args()
    if not DEV_BIN.exists():
        raise SystemExit(f"{DEV_BIN} not found: run `lake build sabrina-dev`")
    checks = args.check or ["xsyntax", "stream", "rdflib"]
    cases = w3c_suite.parse_suite(w3c_suite.fetch_suite())
    expected: Dict[str, Dict[str, str]] = json.loads(EXPECTED_FAILURES.read_text()) if EXPECTED_FAILURES.exists() else {}

    jobs: List[Tuple[str, str, tuple]] = []  # (check, entry id, args)
    skipped_imports = 0
    with tempfile.TemporaryDirectory() as tmp:
        tmpd = Path(tmp)
        for tc in sorted(cases, key=lambda c: c.identifier):
            if args.only and args.only not in tc.identifier:
                continue
            if tc.imports:
                skipped_imports += 1
                continue
            safe = re.sub(r"[^A-Za-z0-9_.-]", "_", tc.identifier)
            for role, docs in sorted(tc.docs.items()):
                paths = {}
                for syn, text in docs.items():
                    p = tmpd / f"{safe}.{role}.{'ofn' if syn == 'fss' else 'rdf'}"
                    p.write_text(text, encoding="utf-8")
                    paths[syn] = p
                key = f"{tc.identifier}/{role}"
                if "xsyntax" in checks and "fss" in paths and "rdfxml" in paths:
                    jobs.append(("xsyntax", key, (paths["fss"], paths["rdfxml"])))
                if "rdfxml" in paths:
                    if "stream" in checks:
                        jobs.append(("stream", key, (paths["rdfxml"],)))
                    if "rdflib" in checks:
                        jobs.append(("rdflib", key, (paths["rdfxml"],)))
        fns = {"xsyntax": check_xsyntax, "stream": check_stream, "rdflib": check_rdflib}
        with cf.ThreadPoolExecutor(args.jobs) as ex:
            results = list(ex.map(lambda j: fns[j[0]](*j[2]), jobs))

    bad = 0
    for check in checks:
        rows = [(k, r) for (c, k, _), r in zip(jobs, results) if c == check]
        unchecked = sum(r == UNCHECKED for _, r in rows)
        rows = [(k, r) for k, r in rows if r != UNCHECKED]
        known = expected.get(f"owl-{check}", {})
        new_fail = [(k, r) for k, r in rows if r is not None and k not in known]
        known_fail = [(k, r) for k, r in rows if r is not None and k in known]
        fixed = [k for k, r in rows if r is None and k in known]
        print(f"W3C OWL 2 documents, {check}: {len(rows) - len(new_fail) - len(known_fail)}/{len(rows)} agree, "
              f"{len(known_fail)} known failures, {len(new_fail)} new failures, {len(fixed)} fixed")
        for k, r in new_fail:
            print(f"  NEW FAILURE {k}: {r}")
        for k in fixed:
            print(f"  FIXED {k}: remove it from expected_failures.json")
        if args.verbose:
            for k, r in known_fail:
                print(f"  known {k}: {r}")
        if unchecked:
            print(f"  ({unchecked} documents unchecked: rdflib returned a relative IRI)")
        bad += len(new_fail) + len(fixed)
    if skipped_imports:
        print(f"({skipped_imports} test cases with imported ontologies skipped)")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
