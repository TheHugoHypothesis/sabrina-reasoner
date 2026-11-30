#!/usr/bin/env python3
"""Compare a SABRINA saturation TSV against a Konclude OWL/XML taxonomy."""

import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import xml.etree.ElementTree as ET


OWL = "http://www.w3.org/2002/07/owl#"
THING, NOTHING = OWL + "Thing", OWL + "Nothing"


def taxonomy(path):
    root = ET.parse(path).getroot()
    tag = f"{{{OWL}}}"
    if root.tag != tag + "Ontology":
        raise ValueError("expected a Konclude OWL/XML ontology")
    prefixes = {"owl": OWL}
    prefixes.update(
        (e.attrib["name"].rstrip(":"), e.attrib["IRI"])
        for e in root.findall(tag + "Prefix")
    )

    def iri(node):
        if "IRI" in node.attrib:
            return node.attrib["IRI"]
        prefix, local = node.attrib["abbreviatedIRI"].split(":", 1)
        return prefixes[prefix] + local

    parents = defaultdict(set)
    for axiom in root:
        if axiom.tag not in (tag + "SubClassOf", tag + "EquivalentClasses"):
            continue
        if not all(c.tag == tag + "Class" for c in axiom):
            continue
        names = list(map(iri, axiom))
        if axiom.tag == tag + "SubClassOf":
            child, parent = names
            parents[child].add(parent)
        else:
            for child in names:
                parents[child].update(names)
    return parents


def compare(report, reference):
    rows = {}
    for line in report.read_text().splitlines():
        if not line:
            continue
        name, status, supers = line.split("\t")
        if not name or name in rows or status not in ("complete", "critical", "clashed", "unrepresented"):
            raise ValueError(f"invalid or duplicate report row for {name!r}")
        rows[name] = (status, set(supers.split()))
    parents = taxonomy(reference)
    signature = set(rows)
    counts = Counter()
    examples = []
    for name, (status, proposed) in rows.items():
        counts[status] += 1
        if status == "unrepresented":
            continue
        entailed = {name, THING}
        pending = list(entailed)
        while pending:
            new = parents[pending.pop()] - entailed
            pending.extend(new)
            entailed.update(new)
        unsat = NOTHING in entailed
        expected = signature if unsat else entailed & signature
        missing, extra = expected - proposed, proposed - expected
        issue = None
        if status == "clashed":
            counts["clashed_confirmed" if unsat else "clashed_mismatch"] += 1
            if not unsat:
                issue = {"reason": "reference_satisfiable"}
        elif extra:
            issue = {"reason": "extra_labels", "classes": sorted(extra)[:5]}
        elif status == "complete":
            if unsat:
                issue = {"reason": "reference_unsatisfiable"}
            elif missing:
                issue = {"reason": "missing_labels", "classes": sorted(missing)[:5]}
            else:
                counts["complete_exact"] += 1
        if issue:
            counts["mismatching_classes"] += 1
            if len(examples) < 10:
                examples.append({"class": name, "status": status, **issue})
    return {"classes": len(rows), **counts, "examples": examples}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, help="TSV from --saturation-report -o")
    parser.add_argument("reference", type=Path, help="Konclude classification in OWL/XML")
    args = parser.parse_args()
    result = compare(args.report, args.reference)
    print(json.dumps(result, sort_keys=True))
    return 1 if result.get("mismatching_classes") else 0


if __name__ == "__main__":
    raise SystemExit(main())
