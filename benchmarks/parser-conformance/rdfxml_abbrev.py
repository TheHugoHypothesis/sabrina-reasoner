"""An RDF/XML writer that uses the abbreviations of RDF 1.1 XML Syntax at random.

It exists to test readers: the same graph written with typed node elements (§2.13), property
attributes (§2.5), nested node elements and `rdf:parseType="Resource"` (§2.11), collections
(`rdf:parseType="Collection"`, §2.16), `rdf:nodeID` (§2.10) and `xml:base` with relative IRIs
(§2.14). Independent of SABRINA; callers check its output with rdflib before using it.
"""
from __future__ import annotations

import random
import re
from collections import defaultdict
from typing import Dict, List, Optional, Tuple
from xml.sax.saxutils import escape, quoteattr

import rdflib
from rdflib import BNode, Literal, URIRef

RDFNS = "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
TYPE, FIRST, REST, NIL = (URIRef(RDFNS + x) for x in ("type", "first", "rest", "nil"))
NCNAME = re.compile(r"^[A-Za-z_][A-Za-z0-9_.-]*$")
XML_INVALID = re.compile("[\x00-\x08\x0b\x0c\x0e-\x1f\ufffe\uffff]")
SIMPLE_REL = re.compile(r"^[A-Za-z0-9_~-][A-Za-z0-9_~.%-]*$")


class Unwritable(Exception):
    """The graph has a term RDF/XML cannot express (a predicate with no NCName suffix, a literal
    with a character XML 1.0 forbids)."""


def split(iri: str) -> Tuple[str, str]:
    """Namespace and local name, with the longest NCName suffix as the local name."""
    for i in range(len(iri)):
        if NCNAME.match(iri[i:]):
            return iri[:i], iri[i:]
    raise Unwritable(iri)


def text(s: str) -> str:
    if XML_INVALID.search(s):
        raise Unwritable("literal with a character XML 1.0 forbids")
    return escape(s).replace("\r", "&#13;")


def attr(s: str) -> str:
    if XML_INVALID.search(s):
        raise Unwritable("attribute with a character XML 1.0 forbids")
    return quoteattr(s).replace("\r", "&#13;").replace("\n", "&#10;").replace("\t", "&#9;")


def serialize(g: rdflib.Graph, rng: random.Random, base: Optional[str] = None) -> str:
    props: Dict = defaultdict(list)
    refs: Dict = defaultdict(int)
    for s, p, o in g:
        props[s].append((p, o))
        if isinstance(o, BNode):
            refs[o] += 1
    for s in props:
        props[s].sort(key=lambda po: (str(po[0]), isinstance(po[1], BNode), str(po[1])))
    ns: Dict[str, str] = {RDFNS: "rdf"}

    def qname(iri: str) -> str:
        n, loc = split(iri)
        if n not in ns:
            ns[n] = f"n{len(ns)}"
        return f"{ns[n]}:{loc}"

    def ref(iri: str) -> str:
        if base and iri.startswith(base) and rng.random() < 0.7:
            rest = iri[len(base):]
            if (rest.startswith("#") and "#" not in base and SIMPLE_REL.match(rest[1:] or "x")) or \
               (base.endswith("/") and SIMPLE_REL.match(rest) and rest not in (".", "..")):
                return rest
        return iri

    def is_list(b) -> bool:
        """`b` heads a well-formed list of resources, each cell used once, with nothing else on it."""
        seen = set()
        while b != NIL:
            if not isinstance(b, BNode) or b in seen or refs[b] != 1 or not nest.get(b) or b in emitted:
                return False
            seen.add(b)
            ps = props.get(b, [])
            if sorted(str(p) for p, _ in ps) != [str(FIRST), str(REST)]:
                return False
            item = dict(ps)[FIRST]
            if isinstance(item, Literal):
                return False
            b = dict(ps)[REST]
        return True

    nest = {b: refs[b] == 1 and rng.random() < 0.8 for b in props if isinstance(b, BNode)}
    emitted: set = set()
    out: List[str] = []

    def node(s, depth: int, top: bool):
        emitted.add(s)
        ps = list(props.get(s, []))
        pad = "  " * depth
        types = [o for p, o in ps if p == TYPE and isinstance(o, URIRef)]
        tag = "rdf:Description"
        if types and rng.random() < 0.6:
            t = rng.choice(types)
            try:
                tag = qname(t)
                ps.remove((TYPE, t))
            except Unwritable:
                pass
        at = ""
        if isinstance(s, URIRef):
            at = f" rdf:about={attr(ref(str(s)))}"
        elif top:
            at = f" rdf:nodeID={attr('b' + str(s))}"
        counts = defaultdict(int)
        for p, _ in ps:
            counts[p] += 1
        rest = []
        for p, o in ps:
            if (isinstance(o, Literal) and o.datatype is None and not o.language and counts[p] == 1
                    and p != TYPE and not re.search(r"[\t\n\r]", str(o)) and rng.random() < 0.5):
                at += f" {qname(str(p))}={attr(str(o))}"
            else:
                rest.append((p, o))
        if not rest:
            out.append(f"{pad}<{tag}{at}/>")
            return
        out.append(f"{pad}<{tag}{at}>")
        for p, o in rest:
            prop(p, o, depth + 1)
        out.append(f"{pad}</{tag}>")

    def item(o, depth: int):
        pad = "  " * depth
        if isinstance(o, URIRef):
            out.append(f"{pad}<rdf:Description rdf:about={attr(ref(str(o)))}/>")
        elif nest.get(o) and o not in emitted:
            node(o, depth, False)
        else:
            out.append(f"{pad}<rdf:Description rdf:nodeID={attr('b' + str(o))}/>")

    def prop(p, o, depth: int):
        pad = "  " * depth
        q = qname(str(p))
        if isinstance(o, URIRef):
            out.append(f"{pad}<{q} rdf:resource={attr(ref(str(o)))}/>")
        elif isinstance(o, Literal):
            a = (f" xml:lang={attr(o.language)}" if o.language else "") + \
                (f" rdf:datatype={attr(str(o.datatype))}" if o.datatype else "")
            out.append(f"{pad}<{q}{a}>{text(str(o))}</{q}>")
        elif nest.get(o) and o not in emitted:
            if is_list(o) and rng.random() < 0.7:
                out.append(f'{pad}<{q} rdf:parseType="Collection">')
                cell = o
                while cell != NIL:
                    emitted.add(cell)
                    d = dict(props[cell])
                    item(d[FIRST], depth + 1)
                    cell = d[REST]
                out.append(f"{pad}</{q}>")
            elif rng.random() < 0.4:
                emitted.add(o)
                out.append(f'{pad}<{q} rdf:parseType="Resource">')
                for p2, o2 in props.get(o, []):
                    prop(p2, o2, depth + 1)
                out.append(f"{pad}</{q}>")
            else:
                out.append(f"{pad}<{q}>")
                node(o, depth + 1, False)
                out.append(f"{pad}</{q}>")
        else:
            out.append(f"{pad}<{q} rdf:nodeID={attr('b' + str(o))}/>")

    roots = sorted((s for s in props if isinstance(s, URIRef) or not nest.get(s)), key=str)
    rng.shuffle(roots)
    for s in roots:
        if s not in emitted:
            node(s, 1, True)
    for s in sorted(props, key=str):  # nested nodes whose only reference sits in a cycle
        if s not in emitted:
            node(s, 1, True)
    decl = "".join(f"\n    xmlns:{p}={attr(n)}" for n, p in sorted(ns.items(), key=lambda kv: kv[1]))
    b = f"\n    xml:base={attr(base)}" if base else ""
    return f'<?xml version="1.0" encoding="UTF-8"?>\n<rdf:RDF{decl}{b}>\n' + "\n".join(out) + "\n</rdf:RDF>\n"
