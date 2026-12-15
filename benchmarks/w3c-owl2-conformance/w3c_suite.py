#!/usr/bin/env python3
"""Load the official W3C OWL 2 conformance test cases.

The OWL Working Group's test cases are archived by W3C as one RDF/XML export,
https://www.w3.org/2009/11/owl-test/all.rdf (489 test cases, 2009-11-18). The
file is downloaded on first use, checked against its SHA-256 and cached under
`$SABRINA_W3C_CACHE` (default `~/.cache/sabrina/w3c-owl2`).

`load_runs` returns one run per (test case, test type): a test case that is
both a consistency and a positive entailment test gives two runs, as in the
OWL 2 Conformance document (§2.2). Species and semantics can be denied with
`owl:NegativePropertyAssertion` (for example, a test that is not in OWL 2 DL);
those denials are honored.
"""

from __future__ import annotations

import hashlib
import os
import urllib.request
import xml.etree.ElementTree as ET
from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict, List, Optional, Set

SUITE_URL = "https://www.w3.org/2009/11/owl-test/all.rdf"
SUITE_SHA256 = "5383f1ddf4cf2f03703a2f886f41d4e5bc375633a1cfa94a03254fd89330f8bb"

RDF = "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
OWL = "http://www.w3.org/2002/07/owl#"
TEST = "http://www.w3.org/2007/OWL/testOntology#"

KINDS = {
    "ConsistencyTest": "consistency",
    "InconsistencyTest": "inconsistency",
    "PositiveEntailmentTest": "positive-entailment",
    "NegativeEntailmentTest": "negative-entailment",
}

# Document properties: (syntax, role).
DOC_PROPS = {
    "fsPremiseOntology": ("fss", "premise"),
    "rdfXmlPremiseOntology": ("rdfxml", "premise"),
    "fsConclusionOntology": ("fss", "conclusion"),
    "rdfXmlConclusionOntology": ("rdfxml", "conclusion"),
    "fsNonConclusionOntology": ("fss", "nonconclusion"),
    "rdfXmlNonConclusionOntology": ("rdfxml", "nonconclusion"),
}


@dataclass
class TestCase:
    iri: str
    identifier: str
    description: str = ""
    status: Optional[str] = None
    types: Set[str] = field(default_factory=set)
    semantics: Set[str] = field(default_factory=set)
    species: Set[str] = field(default_factory=set)
    not_semantics: Set[str] = field(default_factory=set)
    not_species: Set[str] = field(default_factory=set)
    normative_syntax: Set[str] = field(default_factory=set)
    # role -> syntax -> document text
    docs: Dict[str, Dict[str, str]] = field(default_factory=dict)
    imported: List[str] = field(default_factory=list)  # node IRIs
    imports: Dict[str, str] = field(default_factory=dict)  # ontology IRI -> RDF/XML text


@dataclass
class Run:
    case: TestCase
    kind: str  # one of KINDS.values()

    @property
    def run_id(self) -> str:
        return f"{self.case.identifier}#{self.kind}"


def cache_dir() -> Path:
    return Path(os.environ.get("SABRINA_W3C_CACHE", Path.home() / ".cache" / "sabrina" / "w3c-owl2"))


def fetch_suite(path: Optional[Path] = None) -> Path:
    """Return the path of a verified copy of all.rdf, downloading it if needed."""
    target = path or cache_dir() / "all.rdf"
    if not target.is_file():
        target.parent.mkdir(parents=True, exist_ok=True)
        tmp = target.with_suffix(".part")
        with urllib.request.urlopen(SUITE_URL, timeout=120) as resp, open(tmp, "wb") as out:
            out.write(resp.read())
        tmp.replace(target)
    digest = hashlib.sha256(target.read_bytes()).hexdigest()
    if digest != SUITE_SHA256:
        raise RuntimeError(f"{target}: SHA-256 {digest} does not match the W3C export ({SUITE_SHA256})")
    return target


def _local(uri: Optional[str], ns: str) -> Optional[str]:
    if uri and uri.startswith(ns):
        return uri[len(ns):]
    return None


def parse_suite(path: Path) -> List[TestCase]:
    root = ET.parse(path).getroot()
    res_attr = f"{{{RDF}}}resource"
    about_attr = f"{{{RDF}}}about"
    cases: Dict[str, TestCase] = {}
    nodes: Dict[str, ET.Element] = {}

    for el in root:
        about = el.get(about_attr)
        if about:
            nodes[about] = el
        if el.tag != f"{{{TEST}}}TestCase":
            continue
        tc = TestCase(iri=about or "", identifier="")
        for ch in el:
            tag = ch.tag
            res = ch.get(res_attr)
            if tag == f"{{{TEST}}}identifier":
                tc.identifier = (ch.text or "").strip()
            elif tag == f"{{{TEST}}}description":
                tc.description = (ch.text or "").strip()
            elif tag == f"{{{TEST}}}status":
                tc.status = _local(res, TEST)
            elif tag == f"{{{RDF}}}type":
                kind = _local(res, TEST)
                if kind in KINDS:
                    tc.types.add(KINDS[kind])
            elif tag == f"{{{TEST}}}semantics":
                tc.semantics.add(_local(res, TEST) or "")
            elif tag == f"{{{TEST}}}species":
                tc.species.add(_local(res, TEST) or "")
            elif tag == f"{{{TEST}}}normativeSyntax":
                tc.normative_syntax.add(_local(res, TEST) or "")
            elif tag == f"{{{TEST}}}importedOntology":
                tc.imported.append(res or "")
            else:
                name = _local(tag[1:].replace("}", ""), TEST) if tag.startswith("{") else None
                if name in DOC_PROPS:
                    syntax, role = DOC_PROPS[name]
                    tc.docs.setdefault(role, {})[syntax] = ch.text or ""
        cases[tc.iri] = tc

    # Denials: owl:NegativePropertyAssertion(source=test case, property=test:species|semantics, target=...).
    for el in root:
        if el.tag != f"{{{OWL}}}NegativePropertyAssertion":
            continue
        src = prop = tgt = None
        for ch in el:
            if ch.tag == f"{{{OWL}}}sourceIndividual":
                src = ch.get(res_attr)
            elif ch.tag == f"{{{OWL}}}assertionProperty":
                prop = _local(ch.get(res_attr), TEST)
            elif ch.tag == f"{{{OWL}}}targetIndividual":
                tgt = _local(ch.get(res_attr), TEST)
        tc = cases.get(src or "")
        if tc is None or tgt is None:
            continue
        if prop == "species":
            tc.not_species.add(tgt)
        elif prop == "semantics":
            tc.not_semantics.add(tgt)

    # Imported ontologies: separate nodes carrying test:importedOntologyIRI and the document.
    for tc in cases.values():
        for node_iri in tc.imported:
            node = nodes.get(node_iri)
            if node is None:
                continue
            onto_iri = text = None
            for ch in node:
                if ch.tag == f"{{{TEST}}}importedOntologyIRI":
                    onto_iri = ch.get(res_attr) or (ch.text or "").strip()
                elif ch.tag in (f"{{{TEST}}}rdfXmlInputOntology", f"{{{TEST}}}rdfXmlPremiseOntology"):
                    text = ch.text or ""
            if onto_iri and text is not None:
                tc.imports[onto_iri] = text
    return list(cases.values())


def load_runs(path: Optional[Path] = None, *, status: str = "Approved") -> List[Run]:
    """Runs of the test cases of species DL under the direct semantics."""
    cases = parse_suite(fetch_suite(path))
    runs: List[Run] = []
    for tc in sorted(cases, key=lambda c: c.identifier):
        if status and tc.status != status:
            continue
        if "DL" not in tc.species or "DL" in tc.not_species:
            continue
        if "DIRECT" not in tc.semantics or "DIRECT" in tc.not_semantics:
            continue
        for kind in ("consistency", "inconsistency", "positive-entailment", "negative-entailment"):
            if kind in tc.types:
                runs.append(Run(tc, kind))
    return runs


if __name__ == "__main__":
    import collections
    import sys

    runs = load_runs(Path(sys.argv[1]) if len(sys.argv) > 1 else None)
    counts = collections.Counter(r.kind for r in runs)
    print(dict(counts), "total", len(runs))
    syn = collections.Counter(
        tuple(sorted(r.case.docs.get("premise", {}).keys())) for r in runs)
    print("premise syntaxes:", dict(syn))
    print("with imports:", sum(1 for r in runs if r.case.imported),
          "resolved:", sum(1 for r in runs if r.case.imported and len(r.case.imports) == len(r.case.imported)))
