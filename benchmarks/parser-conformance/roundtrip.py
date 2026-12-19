#!/usr/bin/env python3
"""Property-based round trips and metamorphic tests for SABRINA's readers and writers.

Phase 3 of the parser assurance plan (ROADMAP.md). `ofn_gen.py` generates random ontologies over
every OWL 2 constructor, with the parse SABRINA must give for each; `canon.py` compares parses.
For every generated document:

| Property | Check |
| --- | --- |
| `parse-fast`, `parse-reference` | the document parses to exactly the expected axioms (both OFN readers) |
| `ofn-noise`, `ofn-noise-reference` | so does a variant with other whitespace, comments, prefixes, order, axiom annotations and anonymous-individual labels |
| `ofn-shuffle` | a variant with n-ary operands reordered parses to the same normal form |
| `rt-ofn` | the OFN writer's output (`--materialize --format ofn`) reads back exactly |
| `rt-nt` | the RDF graph the RDF writers serialize (`encodeOntologyRDF`) maps back to the same ontology |
| `rt-ttl`, `rt-rdfxml-fast`, `rt-rdfxml-reference` | the Turtle and RDF/XML writers' output reads back to the same ontology |
| `writer-ttl`, `writer-rdfxml` | rdflib reads the writers' output as exactly the graph they were given |
| `reader-turtle`, `reader-turtle-base`, `reader-xml`, `reader-xml-base`, `reader-pretty-xml`, `reader-xml-reference` | rdflib's own serializations of that graph (abbreviated Turtle, `@base` and `xml:base` with relative IRIs, typed node elements, collections) read as the same ontology as SABRINA's |
| `reader-xml-abbrev`, `reader-xml-abbrev-reference` | the same graph written by `rdfxml_abbrev.py` with the RDF/XML abbreviations at random (typed nodes, property attributes, `parseType="Resource"` and `"Collection"`, nested and `rdf:nodeID` blank nodes, `xml:base`) reads the same with both RDF/XML readers |

RDF comparisons use `canon.normal`, which ignores only what the OWL-to-RDF mapping may change
without changing the meaning. A failing document is shrunk (axioms removed, expressions
simplified) to a minimal one, saved under `--out`.

Features known to fail are listed in `expected_failures.json` (`roundtrip-features`): the main run
leaves them out, and each is then probed on its own (`--probe-count` documents with it forced);
a probe that no longer fails makes the run fail, so the list shrinks as bugs are fixed.

    python3 roundtrip.py [--count N] [--seed S] [--jobs N] [--out DIR] [--features all|a,b,...]
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import json
import logging
import os
import random
import re
import subprocess
import sys
import tempfile
import warnings
from collections import Counter
from pathlib import Path
from typing import Dict, List, Optional, Set

import rdflib
from rdflib.compare import isomorphic

rdflib.NORMALIZE_LITERALS = False
logging.getLogger("rdflib").setLevel(logging.CRITICAL)
warnings.filterwarnings("ignore", module="rdflib")
UNCHECKED = "unchecked"  # a graph the syntax cannot express, or a variant rdflib cannot write losslessly

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import canon  # noqa: E402
import ofn_gen as G  # noqa: E402
import rdfxml_abbrev  # noqa: E402

REPO_ROOT = HERE.parents[1]
DEV_BIN = REPO_ROOT / ".lake" / "build" / "bin" / "sabrina-dev"
EXPECTED_FAILURES = HERE / "expected_failures.json"
BASES = ["http://ex.org/dir/", "http://ex.org/onto"]

PROPERTIES = ["parse-fast", "parse-reference", "ofn-noise", "ofn-noise-reference", "ofn-shuffle",
              "rt-ofn", "rt-nt", "rt-ttl", "rt-rdfxml-fast", "rt-rdfxml-reference", "writer-ttl",
              "writer-rdfxml", "reader-turtle", "reader-turtle-base", "reader-xml", "reader-xml-base",
              "reader-pretty-xml", "reader-xml-reference", "reader-xml-abbrev",
              "reader-xml-abbrev-reference"]


class Bad(Exception):
    pass


def dev(args: List[str], timeout: float = 60.0) -> str:
    env = dict(os.environ, LEAN_ABORT_ON_PANIC="1")
    try:
        # Bytes, decoded by hand: text mode would turn a written carriage return into a newline.
        p = subprocess.run([str(DEV_BIN)] + args, capture_output=True, timeout=timeout, env=env)
    except subprocess.TimeoutExpired:
        raise Bad(f"timeout: sabrina-dev {' '.join(args[:1])}")
    p.stdout = p.stdout.decode("utf-8", errors="replace")
    p.stderr = p.stderr.decode("utf-8", errors="replace")
    if p.returncode not in (0, 1) or "PANIC" in p.stderr:
        raise Bad(f"crash (exit {p.returncode}) in sabrina-dev {args[0]}: {p.stderr.strip()[:200]}")
    if p.returncode == 1:
        raise Bad(f"rejected by sabrina-dev {args[0]}: {p.stdout.strip()[:200]}")
    return p.stdout


def parse(path: Path, reader: str = "fast", fmt: Optional[str] = None) -> List[str]:
    args = ["parse", str(path), "--reader", reader, "--annotations"] + (["--format", fmt] if fmt else [])
    return [l for l in dev(args).splitlines() if l]


def rdf_graph(data: str, fmt: str) -> rdflib.Graph:
    g = rdflib.Graph()
    try:
        g.parse(data=data, format=fmt)
    except Exception as e:
        raise Bad(f"rdflib rejects the {fmt} output: {str(e)[:200]}")
    return g


def relabel(lines: List[str], ren: Dict[str, str]) -> List[str]:
    if not ren:
        return lines
    pat = re.compile(r"_:([^\s()]+)(?=[\s)]|$)")
    return [pat.sub(lambda m: "_:" + ren.get(m.group(1), m.group(1)), l) for l in lines]


def check(doc: G.Doc, seed: str, only: Optional[Set[str]] = None) -> Dict[str, str]:
    """The properties `doc` fails, with a detail each (restricted to `only` if given)."""
    fails: Dict[str, str] = {}
    want = lambda p: only is None or p in only
    rng = random.Random(seed)
    exp = G.expected(doc)
    with tempfile.TemporaryDirectory(prefix="sabrina-rt-") as tmp:
        d = Path(tmp)

        def put(name: str, text: str) -> Path:
            p = d / name
            p.write_bytes(text.encode("utf-8"))
            return p

        def run(prop: str, f):
            if want(prop):
                try:
                    r = f()
                    if r:
                        fails[prop] = r
                except Bad as e:
                    fails[prop] = str(e)
                except Refused:
                    fails[prop] = UNCHECKED

        t0 = put("doc.ofn", G.write_ofn(doc, rng, declare_prefixes=True))
        base: Dict[str, List[str]] = {}

        def same(got: List[str], want_: List[str], how) -> Optional[str]:
            a, b = how(want_), how(got)
            return None if a == b else canon.diff(a, b)

        def p_parse(reader):
            got = parse(t0, reader)
            base[reader] = got
            return same(got, exp, canon.strict)
        run("parse-fast", lambda: p_parse("fast"))
        run("parse-reference", lambda: p_parse("reference"))

        labels = sorted({m for l in exp for m in re.findall(r"_:([^\s()]+)", l)})
        ren = {lab: f"q{i}{rng.choice(['', 'z', '_w'])}" for i, lab in enumerate(rng.sample(labels, len(labels)))}
        t1 = put("noise.ofn", G.write_ofn(doc, rng, noise=True, rename=ren))
        run("ofn-noise", lambda: same(parse(t1, "fast"), relabel(exp, ren), canon.strict))
        run("ofn-noise-reference", lambda: same(parse(t1, "reference"), relabel(exp, ren), canon.strict))
        t2 = put("shuffle.ofn", G.write_ofn(doc, rng, noise=True, shuffle=True))
        run("ofn-shuffle", lambda: same(parse(t2, "fast"), exp, canon.normal))

        # Writers. Reference: the expected axioms (so a reader bug above is not blamed twice).
        class Refused(Exception):
            pass

        def rendered(fmt: str) -> Path:
            key = "out." + fmt
            if not (d / key).exists():
                try:
                    put(key, dev(["render", str(t0), "--to", fmt, "--annotations"]))
                except Bad as e:
                    if fmt == "rdfxml" and "RDF/XML cannot write" in str(e):
                        # A graph RDF/XML cannot express: the refusal must be right.
                        try:
                            nt = rdf_graph(rendered("nt").read_bytes().decode("utf-8"), "nt")
                            rdfxml_abbrev.serialize(nt, random.Random(0))
                        except rdfxml_abbrev.Unwritable:
                            raise Refused()
                        raise Bad(f"RDF/XML writer refused a graph RDF/XML can express: {e}")
                    raise
            return d / key
        run("rt-ofn", lambda: same(parse(rendered("ofn"), "fast"), exp, canon.strict))
        run("rt-nt", lambda: same(parse(rendered("nt"), "fast", "turtle"), exp, canon.normal))
        run("rt-ttl", lambda: same(parse(rendered("ttl"), "fast"), exp, canon.normal))
        run("rt-rdfxml-fast", lambda: same(parse(rendered("rdfxml"), "fast"), exp, canon.normal))
        run("rt-rdfxml-reference", lambda: same(parse(rendered("rdfxml"), "reference", "rdfxml"), exp, canon.normal))

        graph: Dict[str, rdflib.Graph] = {}

        def nt_graph() -> rdflib.Graph:
            if "nt" not in graph:
                graph["nt"] = rdf_graph(rendered("nt").read_bytes().decode("utf-8"), "nt")
            return graph["nt"]

        def p_writer(fmt, rdflib_fmt):
            g = rdf_graph(rendered(fmt).read_bytes().decode("utf-8"), rdflib_fmt)
            want_g = nt_graph()
            if isomorphic(g, want_g):
                return None
            extra, missing = sorted(set(g) - set(want_g))[:2], sorted(set(want_g) - set(g))[:2]
            return f"graph differs ({len(g)} vs {len(want_g)} triples); written only {extra}; given only {missing}"
        run("writer-ttl", lambda: p_writer("ttl", "turtle"))
        run("writer-rdfxml", lambda: p_writer("rdfxml", "xml"))

        # Readers on rdflib's serializations of the same graph, against SABRINA's reading of it.
        ref: Dict[str, List[str]] = {}

        def p_reader(fmt: str, rdflib_fmt: str, base_iri: Optional[str], reader: str = "fast"):
            if "nt" not in ref:
                ref["nt"] = parse(rendered("nt"), "fast", "turtle")
            kw = {"base": base_iri} if base_iri else {}
            try:
                if rdflib_fmt == "abbrev":
                    text = rdfxml_abbrev.serialize(nt_graph(), random.Random(f"{seed}:abbrev"), base_iri)
                else:
                    text = nt_graph().serialize(format=rdflib_fmt, **kw)
                back = rdflib.Graph()
                back.parse(data=text, format="turtle" if rdflib_fmt == "turtle" else "xml", publicID=base_iri)
                lossless = isomorphic(back, nt_graph())
            except Exception:  # rdflib cannot write this graph in this syntax (e.g. a predicate it cannot split)
                return UNCHECKED
            if not lossless:
                return UNCHECKED  # e.g. pretty-xml drops triples on list nodes
            p = put(f"rdflib.{rdflib_fmt}.{bool(base_iri)}.{reader}", text)
            return same(parse(p, reader, fmt), ref["nt"], canon.normal)
        b = rng.choice(BASES)
        run("reader-turtle", lambda: p_reader("turtle", "turtle", None))
        run("reader-turtle-base", lambda: p_reader("turtle", "turtle", b))
        run("reader-xml", lambda: p_reader("rdfxml", "xml", None))
        run("reader-xml-base", lambda: p_reader("rdfxml", "xml", b))
        run("reader-pretty-xml", lambda: p_reader("rdfxml", "pretty-xml", None))
        run("reader-xml-reference", lambda: p_reader("rdfxml", "xml", None, "reference"))
        ab = rng.choice([None, b])
        run("reader-xml-abbrev", lambda: p_reader("rdfxml", "abbrev", ab))
        run("reader-xml-abbrev-reference", lambda: p_reader("rdfxml", "abbrev", ab, "reference"))
    return fails


# ---------------------------------------------------------------- shrinking

def shrink(doc: G.Doc, seed: str, prop: str, budget: int = 400) -> G.Doc:
    """A smaller document that still fails `prop`: fewer items and declarations, then simpler
    expressions, greedily (ddmin-style chunk removal first)."""
    calls = [0]

    def fails(d: G.Doc) -> bool:
        calls[0] += 1
        return prop in check(d, seed, {prop})

    def with_(d: G.Doc, **kw) -> G.Doc:
        return G.Doc(**{**d.__dict__, **kw})

    # Declarations of entities the remaining items still use stay: without them the RDF typing
    # would be ambiguous and the minimal document would show a different problem.
    unused = lambda d: [x for x in d.decls if x[1] not in G.used_iris(d)]
    for field in ("items",):
        n = 2
        while calls[0] < budget:
            xs = getattr(doc, field)
            if not xs:
                break
            chunk = max(1, len(xs) // n)
            for i in range(0, len(xs), chunk):
                cand = with_(doc, **{field: xs[:i] + xs[i + chunk:]})
                if calls[0] < budget and fails(cand):
                    doc = cand
                    break
            else:
                if chunk == 1:
                    break
                n *= 2
    for hdr in ("ont", "ver"):
        if getattr(doc, hdr) and calls[0] < budget:
            cand = with_(doc, ont=None, ver=None) if hdr == "ont" else with_(doc, ver=None)
            if fails(cand):
                doc = cand
    classes = [i for k, i in doc.decls if k == "Class"] or ["http://ex.org/onto#C"]
    changed = True
    while changed and calls[0] < budget:
        changed = False
        drop = unused(doc)
        if drop:
            cand = with_(doc, decls=[x for x in doc.decls if x not in drop])
            if fails(cand):
                doc = cand
        for j, it in enumerate(doc.items):
            for it2 in G.rewrites(it, classes):
                if calls[0] >= budget:
                    break
                cand = with_(doc, items=doc.items[:j] + [it2] + doc.items[j + 1:])
                if fails(cand):
                    doc, changed = cand, True
                    break
            if changed:
                break
    return doc


# ---------------------------------------------------------------- driver

def gen(seed: str, features: Set[str], force: Set[str] = frozenset()) -> G.Doc:
    return G.Gen(random.Random("gen:" + seed), features, force).doc()


def run_docs(seeds: List[str], features: Set[str], force: Set[str], jobs: int):
    def one(s):
        doc = gen(s, features, force)
        try:
            return s, doc, check(doc, s)
        except Exception as e:  # a harness error is a failure too, never silently skipped
            return s, doc, {"harness": f"{type(e).__name__}: {e}"}
    with cf.ThreadPoolExecutor(jobs) as ex:
        return list(ex.map(one, seeds))


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--count", type=int, default=200, help="generated documents (default 200)")
    ap.add_argument("--seed", default="1", help="run seed (default 1; `random` for a fresh one)")
    ap.add_argument("--jobs", type=int, default=min(16, os.cpu_count() or 1))
    ap.add_argument("--features", default=None, help="`all`, or a comma-separated list (default: all but the known failures)")
    ap.add_argument("--probe-count", type=int, default=30, help="documents per known-failure probe (0: skip probes)")
    ap.add_argument("--out", type=Path, default=None, help="directory for minimized failing documents")
    ap.add_argument("--no-shrink", action="store_true")
    args = ap.parse_args()
    if not DEV_BIN.exists():
        raise SystemExit(f"{DEV_BIN} not found: run `lake build sabrina-dev`")
    seed = str(random.SystemRandom().randrange(10 ** 9)) if args.seed == "random" else args.seed
    known: Dict[str, str] = json.loads(EXPECTED_FAILURES.read_text()).get("roundtrip-features", {}) \
        if EXPECTED_FAILURES.exists() else {}
    unknown = set(known) - set(G.FEATURES)
    if unknown:
        raise SystemExit(f"expected_failures.json names unknown features {sorted(unknown)}")
    if args.features == "all":
        features = set(G.FEATURES)
    elif args.features is not None:
        features = set(f for f in args.features.split(",") if f)
        if features - set(G.FEATURES):
            raise SystemExit(f"unknown features {sorted(features - set(G.FEATURES))}")
    else:
        features = set(G.FEATURES) - set(known)
    print(f"seed {seed}, {args.count} documents, features: {', '.join(sorted(features))}")

    results = run_docs([f"{seed}:{i}" for i in range(args.count)], features, set(), args.jobs)
    per, unchecked = Counter(), Counter()
    failing = []
    for s, doc, fails in results:
        for p, v in list(fails.items()):
            if v == UNCHECKED:
                unchecked[p] += 1
                del fails[p]
        for p in fails:
            per[p] += 1
        if fails:
            failing.append((s, doc, fails))
    for p in PROPERTIES + (["harness"] if per["harness"] else []):
        n = args.count - unchecked[p]
        extra = f"  ({unchecked[p]} unchecked: not writable in that syntax, by SABRINA (RDF/XML limits) or by rdflib)" if unchecked[p] else ""
        print(f"  {p:22} {n - per[p]:5} / {n}{extra}")
    bad = len(failing)

    if failing:
        out = args.out or Path(tempfile.mkdtemp(prefix="sabrina-roundtrip-"))
        out.mkdir(parents=True, exist_ok=True)
        seen_sigs = set()
        for s, doc, fails in failing[:20]:
            prop = sorted(fails)[0]
            small = doc if args.no_shrink or prop == "harness" else shrink(doc, s, prop)
            text = G.write_ofn(small, random.Random(s))
            detail = check(small, s, {prop}).get(prop, fails[prop]) if prop != "harness" else fails[prop]
            sig = (prop, text)
            if sig in seen_sigs:
                continue
            seen_sigs.add(sig)
            path = out / f"fail-{prop}-{s.replace(':', '_')}.ofn"
            path.write_text(f"# property: {prop}\n# seed: {s}\n# all failing: {', '.join(sorted(fails))}\n"
                            f"# detail: {detail}\n" + text, encoding="utf-8")
            print(f"NEW FAILURE {prop} (seed {s}; also {', '.join(sorted(set(fails) - {prop})) or 'nothing else'}):")
            print(f"  {detail[:400]}")
            print(f"  minimized document: {path}")
            print("    " + "\n    ".join(l for l in text.strip().splitlines() if l)[:1200])

    if args.probe_count and args.features is None and not known:
        print("no known failures: every generator feature is in the run")
    if args.probe_count and args.features is None and known:
        print("known failures (each feature forced on its own):")
        for feat, reason in sorted(known.items()):
            seeds = [f"{seed}:probe:{feat}:{i}" for i in range(args.probe_count)]
            res = run_docs(seeds, features | {feat}, {feat}, args.jobs)
            props = Counter(p for _, _, f in res for p, v in f.items() if v != UNCHECKED)
            n = sum(1 for _, _, f in res if any(v != UNCHECKED for v in f.values()))
            if n == 0:
                print(f"  FIXED {feat}: no document fails any more; remove it from expected_failures.json")
                bad += 1
            else:
                print(f"  {feat}: {n}/{args.probe_count} documents fail ({', '.join(f'{p} {c}' for p, c in props.most_common())})")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
