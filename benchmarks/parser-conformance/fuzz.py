#!/usr/bin/env python3
"""Mutation fuzzing of SABRINA's parsers for crashes, panics, hangs and memory blow-ups.

Two parts.

Mutation: documents from the W3C RDF Turtle and RDF/XML suites, the W3C OWL 2 test cases, the
round-trip generator (written as OFN, and as Turtle and RDF/XML by `sabrina-dev render`) and, if
present, the small files of the local ORE corpus are mutated at byte, token and structure level
and parsed by both readers (`sabrina-dev parse --reader fast|reference`). Every run is its own
process with `LEAN_ABORT_ON_PANIC=1`, a time limit and a resident-memory limit. Rejecting the
input is fine; a signal, a non-0/1 exit, a panic, a timeout or the memory limit is a finding.

Scaling: families of valid documents of growing size (statements, nesting depth, list width,
literal and IRI length, prefixes, comments, entities, ...) are parsed at doubling sizes until a
parse takes about a second. A family whose time grows by more than `--ratio` per doubling grows
faster than the input (quadratic is about 4), and is a finding; so is a crash at some size.

Findings are written to `--out` with the input, the command and the error. Known ones are listed
under "fuzz" in expected_failures.json (by signature); the run fails on a new one, and on a known
scaling finding that no longer occurs.

    python3 benchmarks/parser-conformance/fuzz.py --iterations 2000 --seed 1
    python3 benchmarks/parser-conformance/fuzz.py --only scaling
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import hashlib
import json
import os
import random
import re
import resource
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Callable, Dict, List, Optional, Tuple

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
DEV_BIN = REPO / ".lake" / "build" / "bin" / "sabrina-dev"
EXPECTED_FAILURES = HERE / "expected_failures.json"
CORPUS = Path(os.environ.get("SABRINA_CORPUS_DIR", REPO / "benchmarks/sabrina-vs-reasoners/corpora/formal-owl-corpus"))
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(REPO / "benchmarks" / "w3c-owl2-conformance"))

FORMATS = ("ofn", "turtle", "rdfxml")
EXT = {"ofn": "ofn", "turtle": "ttl", "rdfxml": "rdf"}
READERS = ("fast", "reference")
MAX_INPUT = 4 << 20  # bytes; larger mutants are cut


# ---------------------------------------------------------------------------------------------
# Running one parse


@dataclass
class Run:
    kind: str  # "ok", "rejected", "crash", "panic", "timeout", "memory"
    code: int
    secs: float
    peak_mib: float
    err: str

    @property
    def bad(self) -> bool:
        return self.kind not in ("ok", "rejected")


def rss_mib(pid: int) -> float:
    try:
        with open(f"/proc/{pid}/status") as f:
            for line in f:
                if line.startswith("VmRSS:"):
                    return int(line.split()[1]) / 1024
    except OSError:
        pass
    return 0.0


AS_BACKSTOP = 8 << 30  # bytes of address space; the Lean runtime alone reserves about 4 GiB


def _child_limits() -> None:
    """No core dumps (a crash storm would flood the core-dump handler), and a hard address-space
    limit behind the resident-memory polling."""
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_AS, (AS_BACKSTOP, AS_BACKSTOP))


def run_parse(path: Path, fmt: str, reader: str, timeout: float, mem_mib: float) -> Run:
    args = [str(DEV_BIN), "parse", str(path), "--reader", reader, "--annotations", "--count-only"]
    if reader == "reference":
        args += ["--format", fmt]
    env = dict(os.environ, LEAN_ABORT_ON_PANIC="1")
    with tempfile.TemporaryFile() as errf:
        t0 = time.monotonic()
        p = subprocess.Popen(args, stdout=subprocess.DEVNULL, stderr=errf, env=env, preexec_fn=_child_limits)
        kind = None
        while True:
            pid, status, ru = os.wait4(p.pid, os.WNOHANG)
            if pid:
                break
            el = time.monotonic() - t0
            if el > timeout:
                kind = "timeout"
            elif rss_mib(p.pid) > mem_mib:
                kind = "memory"
            if kind:
                p.kill()
                pid, status, ru = os.wait4(p.pid, 0)
                break
            time.sleep(0.005 if el < 0.1 else 0.02)
        p.returncode = os.waitstatus_to_exitcode(status)  # reaped here, not by Popen
        secs = time.monotonic() - t0
        errf.seek(0)
        err = errf.read(4000).decode("utf-8", "replace")
    code = p.returncode
    if kind is None:
        if code not in (0, 1):
            kind = "crash"
        elif "PANIC" in err:
            kind = "panic"
        else:
            kind = "ok" if code == 0 else "rejected"
    return Run(kind, code, secs, ru.ru_maxrss / 1024, err)


def describe(r: Run) -> str:
    first = next((l for l in r.err.splitlines() if l.strip()), "")
    return f"{r.kind} (exit {r.code}, {r.secs:.1f} s, {r.peak_mib:.0f} MiB){': ' + first[:160] if first else ''}"


# ---------------------------------------------------------------------------------------------
# Seeds


@dataclass
class Seed:
    name: str
    fmt: str
    data: bytes


def seeds_rdf_tests() -> List[Seed]:
    import rdf_tests
    root = rdf_tests.fetch_suites()
    out = []
    for suite, fmt in (("turtle", "turtle"), ("rdfxml", "rdfxml")):
        for t in rdf_tests.load_tests(root, suite):
            out.append(Seed(f"rdf-tests/{suite}/{t.name}", fmt, t.action.read_bytes()))
    return out


def seeds_owl_tests() -> List[Seed]:
    import w3c_suite
    out = []
    for tc in sorted(w3c_suite.parse_suite(w3c_suite.fetch_suite()), key=lambda c: c.identifier):
        if tc.imports:
            continue
        for role, docs in sorted(tc.docs.items()):
            for syn, text in sorted(docs.items()):
                fmt = {"fss": "ofn", "rdfxml": "rdfxml"}.get(syn)
                if fmt:
                    out.append(Seed(f"owl-tests/{tc.identifier}/{role}", fmt, text.encode("utf-8")))
    return out


def seeds_generated(n: int, tmp: Path) -> List[Seed]:
    import ofn_gen as G
    out = []
    for i in range(n):
        doc = G.Gen(random.Random(f"fuzz-gen:{i}"), set(G.FEATURES)).doc()
        ofn = G.write_ofn(doc, random.Random(f"fuzz-write:{i}"), declare_prefixes=True)
        out.append(Seed(f"generated/{i}", "ofn", ofn.encode("utf-8")))
        src = tmp / f"gen-{i}.ofn"
        src.write_text(ofn, encoding="utf-8")
        for to, fmt in (("ttl", "turtle"), ("rdfxml", "rdfxml")):
            p = subprocess.run([str(DEV_BIN), "render", str(src), "--to", to, "--annotations"], capture_output=True,
                               preexec_fn=_child_limits)
            if p.returncode == 0:
                out.append(Seed(f"generated/{i}.{to}", fmt, p.stdout))
    return out


def seeds_ore(limit: int = 30) -> List[Seed]:
    d = CORPUS / "ontologies"
    if not d.is_dir():
        return []
    files = sorted(p for p in d.rglob("*.ofn") if p.stat().st_size <= 32 << 10)[:limit]
    return [Seed(f"ore/{p.stem}", "ofn", p.read_bytes()) for p in files]


# ---------------------------------------------------------------------------------------------
# Mutations. Each takes (data, fmt, rng) and returns (new data, short description).

TOKEN_RE = re.compile(rb"\s+|<[^<>\s]{0,200}>|\"[^\"\n]{0,200}\"|[()\[\]{};,.^@=/]|[^\s()\[\]{};,.^@=/<>\"]+|.", re.S)

DICTIONARY = {
    "ofn": [b"Prefix(", b"Ontology(", b"Import(", b"Annotation(", b"Declaration(", b"Class(", b"ObjectIntersectionOf(",
            b"ObjectUnionOf(", b"ObjectComplementOf(", b"ObjectOneOf(", b"ObjectSomeValuesFrom(", b"ObjectAllValuesFrom(",
            b"ObjectMinCardinality(", b"ObjectExactCardinality(", b"DataSomeValuesFrom(", b"DatatypeRestriction(",
            b"DataOneOf(", b"SubClassOf(", b"EquivalentClasses(", b"SubObjectPropertyOf(", b"ObjectPropertyChain(",
            b"HasKey(", b"DLSafeRule(", b"Body(", b"Head(", b"Variable(", b"ObjectInverseOf(", b"^^", b"@en",
            b"_:x", b":", b"owl:Thing", b"xsd:integer", b"(", b")", b"\"", b"<", b">", b"#", b"\\"],
    "turtle": [b"@prefix", b"@base", b"PREFIX", b"BASE", b"a", b"[", b"]", b"(", b")", b";", b",", b".", b"^^",
               b"@en", b"\"\"\"", b"'''", b"_:b", b"_:", b":", b"<>", b"true", b"false", b"1e9", b".5", b"\\u0000",
               b"\\U0010FFFF", b"\\", b"#", b"rdf:nil", b"owl:Class", b"<<", b">>", b"{", b"}"],
    "rdfxml": [b"<rdf:Description>", b"</rdf:Description>", b"<rdf:RDF>", b"</rdf:RDF>", b"rdf:about=\"#a\"",
               b"rdf:resource=\"#a\"", b"rdf:nodeID=\"n\"", b"rdf:ID=\"i\"", b"rdf:parseType=\"Collection\"",
               b"rdf:parseType=\"Resource\"", b"rdf:parseType=\"Literal\"", b"xml:base=\"http://e/\"", b"xml:lang=\"en\"",
               b"rdf:datatype=\"http://www.w3.org/2001/XMLSchema#integer\"", b"<rdf:li>", b"</rdf:li>",
               b"<![CDATA[", b"]]>", b"<!--", b"-->", b"&amp;", b"&lt;", b"&#0;", b"&#x10FFFF;", b"&undefined;",
               b"<?xml version=\"1.0\"?>", b"<!DOCTYPE rdf:RDF [<!ENTITY e \"http://e/\">]>", b"&e;", b"xmlns:x=\"\"",
               b"xmlns=\"\"", b"<", b">", b"/>", b"=", b"\"", b"'"],
}

OPEN_CLOSE = {
    "ofn": [(b"ObjectIntersectionOf(:A ", b")"), (b"ObjectComplementOf(", b")"), (b"ObjectSomeValuesFrom(:r ", b")"),
            (b"(", b")"), (b"Annotation(:p ", b" \"x\")")],
    "turtle": [(b"[ :p ", b" ]"), (b"( ", b" )"), (b"[", b"]"), (b"(", b")")],
    "rdfxml": [(b"<ex:p><rdf:Description>", b"</rdf:Description></ex:p>"), (b"<ex:p rdf:parseType=\"Resource\">", b"</ex:p>"),
               (b"<ex:p rdf:parseType=\"Collection\"><rdf:Description>", b"</rdf:Description></ex:p>"), (b"<a>", b"</a>")],
}

BAD_BYTES = [b"\x00", b"\xff", b"\xc3", b"\xed\xa0\x80", b"\xf4\x90\x80\x80", b"\xc0\xaf", b"\xe2\x80", b"\r", b"\x1b",
             b"\xef\xbb\xbf", b"\x7f", b"\xc2\x85", b"\xe2\x80\xa8"]


def _span(data: bytes, rng: random.Random, max_len: int = 64) -> Tuple[int, int]:
    if not data:
        return 0, 0
    a = rng.randrange(len(data))
    return a, min(len(data), a + rng.randint(1, max_len))


def m_delete(data, fmt, rng):
    a, b = _span(data, rng)
    return data[:a] + data[b:], f"delete[{a}:{b}]"


def m_duplicate(data, fmt, rng):
    a, b = _span(data, rng, 256)
    k = rng.choice([2, 3, 10, 100])
    return data[:a] + data[a:b] * k + data[b:], f"duplicate[{a}:{b}]x{k}"


def m_swap(data, fmt, rng):
    a, b = _span(data, rng)
    c, d = _span(data, rng)
    if c < a:
        a, b, c, d = c, d, a, b
    if c < b:
        return data, "swap-noop"
    return data[:a] + data[c:d] + data[b:c] + data[a:b] + data[d:], f"swap[{a}:{b}][{c}:{d}]"


def m_bytes(data, fmt, rng):
    i = rng.randrange(len(data) + 1)
    ins = rng.choice(BAD_BYTES) if rng.random() < 0.7 else bytes(rng.randrange(256) for _ in range(rng.randint(1, 8)))
    return data[:i] + ins + data[i:], f"insert-bytes@{i}:{ins!r}"


def m_flip(data, fmt, rng):
    if not data:
        return data, "flip-noop"
    i = rng.randrange(len(data))
    return data[:i] + bytes([data[i] ^ (1 << rng.randrange(8))]) + data[i + 1:], f"flip@{i}"


def m_truncate(data, fmt, rng):
    i = rng.randrange(len(data) + 1)
    return data[:i], f"truncate@{i}"


def _tokens(data: bytes) -> List[bytes]:
    return TOKEN_RE.findall(data)


def m_token(data, fmt, rng):
    ts = _tokens(data)
    if not ts:
        return data, "token-noop"
    i = rng.randrange(len(ts))
    op = rng.choice(["delete", "duplicate", "swap", "replace", "insert"])
    if op == "delete":
        del ts[i]
    elif op == "duplicate":
        ts.insert(i, ts[i])
    elif op == "swap":
        j = rng.randrange(len(ts))
        ts[i], ts[j] = ts[j], ts[i]
    elif op == "replace":
        ts[i] = rng.choice(DICTIONARY[fmt] + ts)
    else:
        ts.insert(i, rng.choice(DICTIONARY[fmt]) + rng.choice([b"", b" "]))
    return b"".join(ts), f"token-{op}@{i}"


def _insert_point(data: bytes, rng: random.Random) -> int:
    """A position just after a token boundary: inside the document's structure, often."""
    cands = [m.end() for m in re.finditer(rb"[\s(>\[]", data)]
    return rng.choice(cands) if cands else rng.randrange(len(data) + 1)


def m_nest(data, fmt, rng):
    o, c = rng.choice(OPEN_CLOSE[fmt])
    depth = rng.choice([10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6])
    depth = min(depth, MAX_INPUT // (len(o) + len(c)))
    balanced = rng.random() < 0.6
    i = _insert_point(data, rng)
    mid = b":A" if fmt != "rdfxml" else b""
    return data[:i] + o * depth + mid + (c * depth if balanced else b"") + data[i:], \
        f"nest{'' if balanced else '-unbalanced'}x{depth}:{o[:24]!r}@{i}"


def m_long(data, fmt, rng):
    n = rng.choice([10 ** 4, 10 ** 5, 10 ** 6, 3 * 10 ** 6])
    which = rng.choice(["iri", "literal", "number", "name", "comment", "space", "escapes"])
    if which == "iri":
        ms = list(re.finditer(rb"<[^<>\s]+>" if fmt != "rdfxml" else rb"\"(http[^\"]*)\"", data))
        if ms:
            m = rng.choice(ms)
            filler = b"<http://e/" + b"a" * n + b">" if fmt != "rdfxml" else b"\"http://e/" + b"a" * n + b"\""
            return data[:m.start()] + filler + data[m.end():], f"long-iri x{n}"
    if which == "literal":
        ms = list(re.finditer(rb"\"[^\"\n]*\"", data))
        if ms:
            m = rng.choice(ms)
            return data[:m.start()] + b"\"" + b"x" * n + b"\"" + data[m.end():], f"long-literal x{n}"
    if which == "number":
        ms = list(re.finditer(rb"\b\d+\b", data))
        if ms:
            m = rng.choice(ms)
            return data[:m.start()] + b"9" * min(n, 10 ** 5) + data[m.end():], f"huge-number x{min(n, 10 ** 5)}"
    if which == "escapes":
        ms = list(re.finditer(rb"\"[^\"\n]*\"", data))
        if ms and fmt != "rdfxml":
            m = rng.choice(ms)
            return data[:m.start()] + b"\"" + b"\\u00e9\\\"" * (n // 8) + b"\"" + data[m.end():], f"literal-escapes x{n // 8}"
    i = _insert_point(data, rng)
    if which == "name":
        filler = b":" + b"n" * n if fmt != "rdfxml" else b"<ex:" + b"n" * n + b"/>"
    elif which == "comment":
        filler = (b"<!--" + b"c" * n + b"-->") if fmt == "rdfxml" else (b"#" + b"c" * n + b"\n")
    else:
        filler = b" " * n
    return data[:i] + filler + data[i:], f"long-{which} x{n}@{i}"


def m_text(data, fmt, rng):
    op = rng.choice(["bom", "crlf", "cr", "nul-end", "double-bom", "latin1"])
    if op == "bom":
        return b"\xef\xbb\xbf" + data, "bom"
    if op == "double-bom":
        return b"\xef\xbb\xbf\xef\xbb\xbf" + data, "double-bom"
    if op == "crlf":
        return data.replace(b"\n", b"\r\n"), "crlf"
    if op == "cr":
        return data.replace(b"\n", b"\r"), "cr"
    if op == "nul-end":
        return data + b"\x00", "nul-end"
    return data.decode("utf-8", "replace").encode("latin-1", "replace"), "latin1"


def m_xml(data, fmt, rng):
    """RDF/XML: entities, CDATA, DOCTYPE, processing instructions, attribute quirks."""
    op = rng.choice(["entity-expansion", "entity-recursive", "entity-undefined", "cdata", "pi", "doctype-ext", "attr-dup",
                     "ns-redeclare", "many-attrs"])
    i = _insert_point(data, rng)
    if op == "entity-expansion":
        k = rng.choice([3, 5, 8])
        ents = b"<!ENTITY e0 \"lolololololololololo\">" + b"".join(
            b"<!ENTITY e%d \"%s\">" % (j, b"&e%d;" % (j - 1) * 10) for j in range(1, k + 1))
        doc = b"<?xml version=\"1.0\"?><!DOCTYPE rdf:RDF [" + ents + b"]>" + re.sub(rb"^\s*<\?xml[^>]*\?>", b"", data)
        return doc.replace(b"</rdf:Description>", b"<rdfs:label>&e%d;</rdfs:label></rdf:Description>" % k, 1), f"entity-expansion depth {k}"
    if op == "entity-recursive":
        doc = b"<!DOCTYPE rdf:RDF [<!ENTITY a \"&b;\"><!ENTITY b \"&a;\">]>" + re.sub(rb"^\s*<\?xml[^>]*\?>", b"", data)
        return doc.replace(b"</rdf:Description>", b"<rdfs:label>&a;</rdfs:label></rdf:Description>", 1), "entity-recursive"
    if op == "entity-undefined":
        return data[:i] + b"&nope;" + data[i:], f"entity-undefined@{i}"
    if op == "cdata":
        return data[:i] + b"<![CDATA[" + b"<x>]]" * rng.randint(1, 50) + b"]]>" + data[i:], f"cdata@{i}"
    if op == "pi":
        return data[:i] + b"<?pi " + b"?" * 100 + b"?>" + data[i:], f"pi@{i}"
    if op == "doctype-ext":
        return b"<!DOCTYPE rdf:RDF SYSTEM \"file:///etc/passwd\">" + data, "doctype-external"
    if op == "attr-dup":
        return data.replace(b"rdf:about=", b"rdf:about=\"#x\" rdf:about=", 1), "attr-duplicate"
    if op == "ns-redeclare":
        return data.replace(b"<rdf:Description", b"<rdf:Description xmlns:rdf=\"http://e/not-rdf#\"", 1), "ns-redeclare-rdf"
    n = rng.choice([100, 10 ** 4, 10 ** 5])
    attrs = b"".join(b" ex:p%d=\"v\"" % j for j in range(n))
    return data.replace(b"<rdf:Description", b"<rdf:Description xmlns:ex=\"http://e/\"" + attrs, 1), f"many-attrs x{n}"


MUTATORS: List[Tuple[Callable, float, Tuple[str, ...]]] = [
    (m_delete, 3, FORMATS), (m_duplicate, 2, FORMATS), (m_swap, 2, FORMATS), (m_bytes, 2, FORMATS),
    (m_flip, 2, FORMATS), (m_truncate, 1, FORMATS), (m_token, 6, FORMATS), (m_nest, 1.5, FORMATS),
    (m_long, 1.5, FORMATS), (m_text, 1, FORMATS), (m_xml, 2, ("rdfxml",)),
]


def mutate(seed: Seed, rng: random.Random) -> Tuple[bytes, List[str]]:
    data, log = seed.data, []
    for _ in range(rng.choice([1, 1, 1, 2, 2, 3, 4])):
        ms = [(f, w) for f, w, fmts in MUTATORS if seed.fmt in fmts]
        f = rng.choices([f for f, _ in ms], [w for _, w in ms])[0]
        data, d = f(data, seed.fmt, rng)
        log.append(d)
    return data[:MAX_INPUT], log


# ---------------------------------------------------------------------------------------------
# Minimizing a finding (ddmin over chunks, then lines)


def shrink(data: bytes, still: Callable[[bytes], bool], budget: int) -> bytes:
    n = 2
    while len(data) >= 2 and budget > 0:
        size = max(1, len(data) // n)
        chunks = [data[i:i + size] for i in range(0, len(data), size)]
        reduced = False
        for i in range(len(chunks)):
            cand = b"".join(chunks[:i] + chunks[i + 1:])
            budget -= 1
            if still(cand):
                data, n, reduced = cand, max(n - 1, 2), True
                break
            if budget <= 0:
                break
        if not reduced:
            if size == 1:
                break
            n = min(len(data), n * 2)
    return data


# ---------------------------------------------------------------------------------------------
# Scaling families: (name, format, n0, cap, builder n -> bytes). All documents are valid.

OFN_HEAD = b"Prefix(:=<http://e/>)\nPrefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\nOntology(<http://e/o>\n"
TTL_HEAD = b"@prefix : <http://e/> .\n@prefix owl: <http://www.w3.org/2002/07/owl#> .\n"
XML_HEAD = (b"<?xml version=\"1.0\"?>\n<rdf:RDF xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\" "
            b"xmlns:rdfs=\"http://www.w3.org/2000/01/rdf-schema#\" xmlns:owl=\"http://www.w3.org/2002/07/owl#\" "
            b"xmlns:ex=\"http://e/\">\n")
XML_TAIL = b"</rdf:RDF>\n"


def ofn(body: bytes) -> bytes:
    return OFN_HEAD + body + b")\n"


def xml(body: bytes) -> bytes:
    return XML_HEAD + body + XML_TAIL


def _j(parts) -> bytes:
    return b"".join(parts)


FAMILIES: List[Tuple[str, str, int, int, Callable[[int], bytes]]] = [
    # OFN
    ("axioms", "ofn", 1000, 1 << 22, lambda n: ofn(_j(b"SubClassOf(:C%d :C%d)\n" % (i, i + 1) for i in range(n)))),
    ("nest-intersection", "ofn", 250, 1 << 21, lambda n: ofn(b"SubClassOf(:A " + b"ObjectIntersectionOf(:B " * n + b":C" + b")" * n + b")\n")),
    ("nest-some", "ofn", 250, 1 << 21, lambda n: ofn(b"SubClassOf(:A " + b"ObjectSomeValuesFrom(:r " * n + b":C" + b")" * n + b")\n")),
    ("nest-complement", "ofn", 250, 1 << 21, lambda n: ofn(b"SubClassOf(:A " + b"ObjectComplementOf(" * n + b":C" + b")" * n + b")\n")),
    ("union-wide", "ofn", 1000, 1 << 22, lambda n: ofn(b"SubClassOf(:A ObjectUnionOf(" + _j(b":C%d " % i for i in range(n)) + b"))\n")),
    ("oneof-wide", "ofn", 1000, 1 << 22, lambda n: ofn(b"EquivalentClasses(:A ObjectOneOf(" + _j(b":i%d " % i for i in range(n)) + b"))\n")),
    ("equivalent-wide", "ofn", 1000, 1 << 22, lambda n: ofn(b"EquivalentClasses(" + _j(b":C%d " % i for i in range(n)) + b")\n")),
    ("chain-long", "ofn", 1000, 1 << 21, lambda n: ofn(b"SubObjectPropertyOf(ObjectPropertyChain(" + _j(b":r%d " % i for i in range(n)) + b") :s)\n")),
    ("annotations-many", "ofn", 1000, 1 << 21, lambda n: ofn(b"SubClassOf(" + b"Annotation(:p \"x\") " * n + b":A :B)\n")),
    ("literal-long", "ofn", 1 << 14, 1 << 25, lambda n: ofn(b"DataPropertyAssertion(:p :a \"" + b"x" * n + b"\")\n")),
    ("literal-escapes", "ofn", 1 << 12, 1 << 23, lambda n: ofn(b"DataPropertyAssertion(:p :a \"" + b"\\\"" * n + b"\")\n")),
    ("iri-long", "ofn", 1 << 14, 1 << 25, lambda n: ofn(b"Declaration(Class(<http://e/" + b"a" * n + b">))\n")),
    ("comment-long", "ofn", 1 << 14, 1 << 25, lambda n: ofn(b"# " + b"x" * n + b"\nDeclaration(Class(:A))\n")),
    ("prefixes", "ofn", 500, 1 << 20, lambda n: _j(b"Prefix(p%d:=<http://e/%d/>)\n" % (i, i) for i in range(n)) + b"Ontology(" + _j(b"Declaration(Class(p%d:A))\n" % i for i in range(n)) + b")\n"),
    ("bnodes", "ofn", 1000, 1 << 21, lambda n: ofn(_j(b"ObjectPropertyAssertion(:r _:b%d _:b%d)\n" % (i, i + 1) for i in range(n)))),
    ("rule-atoms", "ofn", 500, 1 << 20, lambda n: ofn(b"DLSafeRule(Body(" + _j(b"ClassAtom(:C%d Variable(<urn:v:x>)) " % i for i in range(n)) + b") Head(ClassAtom(:D Variable(<urn:v:x>))))\n")),
    # Turtle
    ("triples", "turtle", 1000, 1 << 22, lambda n: TTL_HEAD + _j(b":C%d a owl:Class .\n" % i for i in range(n))),
    ("nest-bnode", "turtle", 250, 1 << 21, lambda n: TTL_HEAD + b":a :p " + b"[ :p " * n + b":b" + b" ]" * n + b" .\n"),
    ("nest-list", "turtle", 250, 1 << 21, lambda n: TTL_HEAD + b":a :p " + b"( " * n + b":b" + b" )" * n + b" .\n"),
    ("list-wide", "turtle", 1000, 1 << 22, lambda n: TTL_HEAD + b":a :p ( " + _j(b":x%d " % i for i in range(n)) + b") .\n"),
    ("union-list", "turtle", 1000, 1 << 22, lambda n: TTL_HEAD + b":A owl:unionOf ( " + _j(b":C%d " % i for i in range(n)) + b") .\n" + _j(b":C%d a owl:Class .\n" % i for i in range(n))),
    ("semicolons", "turtle", 1000, 1 << 22, lambda n: TTL_HEAD + b":a " + b" ;\n".join(b":p%d :b" % i for i in range(n)) + b" .\n"),
    ("commas", "turtle", 1000, 1 << 22, lambda n: TTL_HEAD + b":a :p " + b", ".join(b":b%d" % i for i in range(n)) + b" .\n"),
    ("ttl-literal-long", "turtle", 1 << 14, 1 << 25, lambda n: TTL_HEAD + b":a :p \"" + b"x" * n + b"\" .\n"),
    ("ttl-literal-long3", "turtle", 1 << 14, 1 << 25, lambda n: TTL_HEAD + b":a :p \"\"\"" + b"x\n" * (n // 2) + b"\"\"\" .\n"),
    ("ttl-escapes", "turtle", 1 << 12, 1 << 23, lambda n: TTL_HEAD + b":a :p \"" + b"\\u00e9" * n + b"\" .\n"),
    ("ttl-iri-long", "turtle", 1 << 14, 1 << 25, lambda n: TTL_HEAD + b"<http://e/" + b"a" * n + b"> a owl:Class .\n"),
    ("ttl-pname-long", "turtle", 1 << 14, 1 << 25, lambda n: TTL_HEAD + b":" + b"a" * n + b" a owl:Class .\n"),
    ("ttl-comment-long", "turtle", 1 << 14, 1 << 25, lambda n: TTL_HEAD + b"# " + b"x" * n + b"\n:a a owl:Class .\n"),
    ("ttl-prefixes", "turtle", 500, 1 << 20, lambda n: _j(b"@prefix p%d: <http://e/%d/> .\n" % (i, i) for i in range(n)) + _j(b"p%d:A a <http://www.w3.org/2002/07/owl#Class> .\n" % i for i in range(n))),
    ("ttl-bnodes", "turtle", 1000, 1 << 22, lambda n: TTL_HEAD + _j(b"_:b%d :p _:b%d .\n" % (i, i + 1) for i in range(n))),
    # RDF/XML
    ("descriptions", "rdfxml", 1000, 1 << 21, lambda n: xml(_j(b"<owl:Class rdf:about=\"http://e/C%d\"/>\n" % i for i in range(n)))),
    ("nest-node", "rdfxml", 250, 1 << 20, lambda n: xml(b"<rdf:Description rdf:about=\"http://e/a\">" + b"<ex:p><rdf:Description>" * n + b"</rdf:Description></ex:p>" * n + b"</rdf:Description>\n")),
    ("nest-resource", "rdfxml", 250, 1 << 20, lambda n: xml(b"<rdf:Description rdf:about=\"http://e/a\">" + b"<ex:p rdf:parseType=\"Resource\">" * n + b"</ex:p>" * n + b"</rdf:Description>\n")),
    ("collection-wide", "rdfxml", 1000, 1 << 21, lambda n: xml(b"<owl:Class rdf:about=\"http://e/A\"><owl:unionOf rdf:parseType=\"Collection\">" + _j(b"<owl:Class rdf:about=\"http://e/C%d\"/>" % i for i in range(n)) + b"</owl:unionOf></owl:Class>\n")),
    ("li-many", "rdfxml", 1000, 1 << 21, lambda n: xml(b"<rdf:Bag rdf:about=\"http://e/b\">" + _j(b"<rdf:li rdf:resource=\"http://e/x%d\"/>" % i for i in range(n)) + b"</rdf:Bag>\n")),
    ("props-many", "rdfxml", 1000, 1 << 21, lambda n: xml(b"<rdf:Description rdf:about=\"http://e/a\">" + _j(b"<ex:p%d rdf:resource=\"http://e/b\"/>" % i for i in range(n)) + b"</rdf:Description>\n")),
    ("attrs-many", "rdfxml", 1000, 1 << 21, lambda n: xml(b"<rdf:Description rdf:about=\"http://e/a\"" + _j(b" ex:p%d=\"v\"" % i for i in range(n)) + b"/>\n")),
    ("namespaces-many", "rdfxml", 500, 1 << 20, lambda n: XML_HEAD[:-2] + _j(b" xmlns:n%d=\"http://e/%d/\"" % (i, i) for i in range(n)) + b">\n" + _j(b"<n%d:C rdf:about=\"http://e/a\"/>\n" % i for i in range(n)) + XML_TAIL),
    ("xml-literal-long", "rdfxml", 1 << 14, 1 << 25, lambda n: xml(b"<rdf:Description rdf:about=\"http://e/a\"><ex:p>" + b"x" * n + b"</ex:p></rdf:Description>\n")),
    ("xml-entities", "rdfxml", 1 << 12, 1 << 23, lambda n: xml(b"<rdf:Description rdf:about=\"http://e/a\"><ex:p>" + b"&amp;" * n + b"</ex:p></rdf:Description>\n")),
    ("xml-charrefs", "rdfxml", 1 << 12, 1 << 23, lambda n: xml(b"<rdf:Description rdf:about=\"http://e/a\"><ex:p>" + b"&#233;" * n + b"</ex:p></rdf:Description>\n")),
    ("xml-cdata-long", "rdfxml", 1 << 14, 1 << 25, lambda n: xml(b"<rdf:Description rdf:about=\"http://e/a\"><ex:p><![CDATA[" + b"x" * n + b"]]></ex:p></rdf:Description>\n")),
    ("xml-xmlliteral", "rdfxml", 500, 1 << 20, lambda n: xml(b"<rdf:Description rdf:about=\"http://e/a\"><ex:p rdf:parseType=\"Literal\">" + b"<x:a xmlns:x=\"http://x/\">" * n + b"</x:a>" * n + b"</ex:p></rdf:Description>\n")),
    ("xml-comment-long", "rdfxml", 1 << 14, 1 << 25, lambda n: xml(b"<!-- " + b"x" * n + b" -->\n<owl:Class rdf:about=\"http://e/A\"/>\n")),
    ("xml-iri-long", "rdfxml", 1 << 14, 1 << 25, lambda n: xml(b"<owl:Class rdf:about=\"http://e/" + b"a" * n + b"\"/>\n")),
    ("xml-base-relative", "rdfxml", 1000, 1 << 21, lambda n: xml(_j(b"<owl:Class rdf:about=\"../a/./b/../C%d\"/>\n" % i for i in range(n))).replace(b"<rdf:RDF ", b"<rdf:RDF xml:base=\"http://e/x/y/z\" ", 1)),
]


@dataclass
class Scale:
    family: str
    fmt: str
    reader: str
    points: List[Tuple[int, int, float]] = field(default_factory=list)  # (n, bytes, secs)
    problem: Optional[str] = None
    input: Optional[bytes] = None


def scale_family(fam, reader: str, tmp: Path, args, baseline: float) -> Scale:
    name, fmt, n, cap, build = fam
    s = Scale(name, fmt, reader)
    path = tmp / f"scale-{name}-{reader}.{EXT[fmt]}"
    while n <= cap:
        data = build(n)
        path.write_bytes(data)
        best = None
        for _ in range(2):
            r = run_parse(path, fmt, reader, args.scale_timeout, args.scale_mem_mib)
            if r.bad:
                s.problem, s.input = f"{describe(r)} at n={n} ({len(data)} bytes)", data
                return s
            best = r.secs if best is None else min(best, r.secs)
            if r.secs > 1.0:
                break
        t = max(best - baseline, 0.001)
        s.points.append((n, len(data), t))
        if len(s.points) >= 2:
            (n1, _, t1), (n2, _, t2) = s.points[-2], s.points[-1]
            if t1 >= args.scale_min_secs and t2 / t1 > args.ratio:
                s.problem = f"time x{t2 / t1:.1f} when n doubles ({n1}: {t1:.2f} s, {n2}: {t2:.2f} s)"
                s.input = data
                return s
        # Stop at the target only once a doubling has been compared above the noise floor: a
        # quadratic family could otherwise jump from just under the floor to over the target.
        checked = len(s.points) >= 2 and s.points[-2][2] >= args.scale_min_secs
        if t >= args.scale_target_secs and (checked or t >= args.scale_timeout / 8):
            return s
        n *= 2
    return s


# ---------------------------------------------------------------------------------------------


@dataclass
class Finding:
    signature: str
    detail: str
    seed: str
    log: List[str]
    data: bytes
    fmt: str
    reader: str


def signature(kind: str, fmt: str, reader: str, err: str) -> str:
    """Stable across inputs: the kind, the format and reader, and the error's first words."""
    first = next((l for l in err.splitlines() if l.strip()), "")
    first = re.sub(r"\d+", "N", first)[:60]
    return f"{kind}:{fmt}:{reader}:{first}" if kind in ("crash", "panic") else f"{kind}:{fmt}:{reader}"


def save(out: Path, f: Finding) -> Path:
    h = hashlib.sha256(f.data).hexdigest()[:12]
    safe = re.sub(r"[^A-Za-z0-9_.-]+", "_", f.signature)[:80]
    p = out / f"{safe}-{h}.{EXT[f.fmt]}"
    p.write_bytes(f.data)
    cmd = f"sabrina-dev parse {p.name} --reader {f.reader} --annotations --count-only" + (f" --format {f.fmt}" if f.reader == "reference" else "")
    p.with_suffix(p.suffix + ".txt").write_text(
        f"signature: {f.signature}\n{f.detail}\nseed: {f.seed}\nmutations: {'; '.join(f.log)}\nbytes: {len(f.data)}\ncommand: {cmd}\n")
    return p


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--only", choices=["mutation", "scaling"])
    ap.add_argument("--iterations", type=int, default=1000, help="mutants (each parsed by both readers)")
    ap.add_argument("--seed", default="1")
    ap.add_argument("--jobs", type=int, default=min(16, os.cpu_count() or 1))
    ap.add_argument("--timeout", type=float, default=20.0, help="seconds per parse of a mutant")
    ap.add_argument("--mem-mib", type=float, default=2048)
    ap.add_argument("--generated", type=int, default=20, help="generator documents among the seeds")
    ap.add_argument("--shrink-budget", type=int, default=150)
    ap.add_argument("--family", action="append", help="scaling: only these families")
    ap.add_argument("--scale-jobs", type=int, default=4, help="scaling runs in parallel (timing noise grows with load)")
    ap.add_argument("--scale-timeout", type=float, default=60.0)
    ap.add_argument("--scale-mem-mib", type=float, default=4096)
    ap.add_argument("--scale-target-secs", type=float, default=1.0)
    ap.add_argument("--scale-min-secs", type=float, default=0.25)
    ap.add_argument("--ratio", type=float, default=3.0)
    ap.add_argument("--out", type=Path, help="where findings go (default: a new directory under TMPDIR)")
    args = ap.parse_args()
    if not DEV_BIN.exists():
        raise SystemExit(f"{DEV_BIN} not found: run `lake build sabrina-dev`")
    out = args.out or Path(tempfile.mkdtemp(prefix="sabrina-fuzz-"))
    out.mkdir(parents=True, exist_ok=True)
    expected: Dict[str, str] = json.loads(EXPECTED_FAILURES.read_text()).get("fuzz", {}) if EXPECTED_FAILURES.exists() else {}
    findings: Dict[str, Finding] = {}
    scaled: List[Scale] = []
    t_start = time.monotonic()

    with tempfile.TemporaryDirectory(prefix="sabrina-fuzz-") as tmpd:
        tmp = Path(tmpd)
        tiny = tmp / "tiny.ofn"
        tiny.write_bytes(ofn(b""))
        baseline = min(run_parse(tiny, "ofn", "fast", 30, 4096).secs for _ in range(5))

        if args.only != "scaling":
            seeds = seeds_rdf_tests() + seeds_owl_tests() + seeds_generated(args.generated, tmp) + seeds_ore()
            by_src = {}
            for s in seeds:
                by_src[s.name.split("/")[0]] = by_src.get(s.name.split("/")[0], 0) + 1
            print(f"seeds: {len(seeds)} ({', '.join(f'{k} {v}' for k, v in sorted(by_src.items()))}); "
                  f"startup {baseline * 1000:.0f} ms; findings in {out}")
            rng = random.Random(f"fuzz:{args.seed}")
            jobs = []
            for i in range(args.iterations):
                sd = rng.choice(seeds)
                data, log = mutate(sd, random.Random(f"fuzz:{args.seed}:{i}"))
                jobs.append((i, sd, data, log))

            def one(job):
                i, sd, data, log = job
                path = tmp / f"m{i}.{EXT[sd.fmt]}"
                path.write_bytes(data)
                res = []
                for reader in READERS:
                    r = run_parse(path, sd.fmt, reader, args.timeout, args.mem_mib)
                    if r.bad:
                        res.append((reader, r))
                path.unlink()
                return job, res

            counts: Dict[str, int] = {}
            stats = {"runs": 0, "rejected": 0}
            with cf.ThreadPoolExecutor(args.jobs) as ex:
                for (i, sd, data, log), res in ex.map(one, jobs):
                    stats["runs"] += 2
                    for reader, r in res:
                        sig = signature(r.kind, sd.fmt, reader, r.err)
                        counts[sig] = counts.get(sig, 0) + 1
                        if sig in findings or len(findings) > 200:
                            continue
                        # Confirm, then minimize (crashes and panics only: hangs are slow to shrink).
                        path = tmp / f"f{i}.{EXT[sd.fmt]}"

                        def same(cand: bytes, reader=reader, sig=sig, fmt=sd.fmt) -> bool:
                            path.write_bytes(cand)
                            r2 = run_parse(path, fmt, reader, args.timeout, args.mem_mib)
                            return r2.bad and signature(r2.kind, fmt, reader, r2.err) == sig
                        if not same(data):
                            counts[sig] -= 1
                            continue
                        small = shrink(data, same, args.shrink_budget) if r.kind in ("crash", "panic") else data
                        findings[sig] = Finding(sig, describe(r), sd.name, log, small, sd.fmt, reader)
                        print(f"  finding {sig}  [{sd.name}: {'; '.join(log)}]", flush=True)
            print(f"mutation: {args.iterations} mutants, {stats['runs']} parses, {len(findings)} distinct findings "
                  f"in {time.monotonic() - t_start:.0f} s")
            for sig, c in sorted(counts.items()):
                if c:
                    print(f"  {c:5d}  {sig}")

        if args.only != "mutation":
            fams = [f for f in FAMILIES if not args.family or f[0] in args.family]
            t1 = time.monotonic()
            with cf.ThreadPoolExecutor(args.scale_jobs) as ex:
                scaled = list(ex.map(lambda fr: scale_family(fr[0], fr[1], tmp, args, baseline),
                                     [(f, r) for f in fams for r in READERS]))
            # Timing is noisy on shared machines: a growth finding counts only if it repeats,
            # measured alone. A crash or a limit needs no second run.
            by_name = {f[0]: f for f in fams}
            for k, s in enumerate(scaled):
                if s.problem and s.problem.startswith("time x"):
                    again = scale_family(by_name[s.family], s.reader, tmp, args, baseline)
                    if not again.problem:
                        print(f"  (not repeated: {s.fmt} {s.family} {s.reader}: {s.problem})")
                    scaled[k] = again
            print(f"scaling: {len(fams)} families x {len(READERS)} readers in {time.monotonic() - t1:.0f} s")
            for s in scaled:
                last = s.points[-1] if s.points else None
                top = f"n={last[0]} ({last[1] / 1024:.0f} KiB) {last[2]:.2f} s" if last else "-"
                print(f"  {'FAIL' if s.problem else 'ok  '} {s.fmt:7} {s.family:20} {s.reader:9} {top}{'  ' + s.problem if s.problem else ''}")
                if s.problem:
                    sig = f"scaling:{s.fmt}:{s.family}:{s.reader}"
                    findings[sig] = Finding(sig, s.problem, f"family {s.family}", [], s.input or b"", s.fmt, s.reader)

    new = [f for sig, f in findings.items() if sig not in expected]
    for f in findings.values():
        save(out, f)
    fixed = [sig for sig in expected if sig.startswith("scaling:") and args.only != "mutation"
             and (not args.family or sig.split(":")[2] in args.family) and sig not in findings]
    for sig in fixed:
        print(f"  FIXED {sig}: remove it from expected_failures.json")
    for f in new:
        print(f"  NEW {f.signature}: {f.detail}")
    print(f"{len(findings)} findings ({len(new)} new) in {out}")
    return 1 if new or fixed else 0


if __name__ == "__main__":
    sys.exit(main())
