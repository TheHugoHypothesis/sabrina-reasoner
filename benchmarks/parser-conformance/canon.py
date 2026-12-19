"""Canonical forms of `sabrina-dev parse` output, for comparing parsed ontologies.

`sabrina-dev parse` prints one line per item (`decl`, `axiom`, `rule`, `annotation`, the
header lines and `unmapped N`) in Functional-Style Syntax with full IRIs. Two comparisons:

- `strict(lines)`: the sorted lines, as printed. Used where the parse must give exactly the
  expected abstract syntax (a document against the generator's expected axioms, or the OFN
  writer's output read back).
- `normal(lines)`: a normal form that ignores only what an RDF round trip may change without
  changing the meaning:
  * n-ary intersections and unions are flattened, their units (`owl:Thing`, `owl:Nothing`,
    `rdfs:Literal`, `DataComplementOf(rdfs:Literal)`) dropped and their operands sorted and
    deduplicated; so are `ObjectOneOf`, `DataOneOf` and datatype restriction facets;
  * equivalence and sameness axioms are merged into equivalence classes, disjointness and
    difference axioms expanded into pairs (`EquivalentClasses(a b c)` against `a ≡ b`, `b ≡ c`);
  * `ObjectPropertyAssertion(ObjectInverseOf(r) a b)` becomes `ObjectPropertyAssertion(r b a)`,
    the arguments of `InverseObjectProperties`, `DisjointUnion` and `HasKey` are sorted;
  * language tags are lower-cased (RDF 1.1 §3.3), and `"x@"^^rdf:PlainLiteral` is `"x"^^xsd:string`;
  * anonymous individuals are renamed by their position in the ontology, so a renaming is
    invisible but two individuals merged into one are not.

Lexical forms are kept exactly: `"01"^^xsd:integer` and `"1"^^xsd:integer` differ.
"""
from __future__ import annotations

import hashlib
import re
from typing import Dict, List, Tuple, Union

OWL = "http://www.w3.org/2002/07/owl#"
RDF = "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
RDFS = "http://www.w3.org/2000/01/rdf-schema#"
XSD = "http://www.w3.org/2001/XMLSchema#"
PLAIN = RDF + "PlainLiteral"
XSTRING = XSD + "string"

Node = Union[Tuple, str]
ANON = re.compile(r"_:[^\s()]+")


def strict(lines: List[str]) -> List[str]:
    """An ontology is a set of axioms: two generated trees may print as the same axiom."""
    return sorted(set(lines))


# ---------------------------------------------------------------- parsing canonical lines

def _tokens(s: str) -> List[Tuple[str, str, str]]:
    """Tokens of one canonical line: ('iri', s), ('lit', lex, dt), ('anon', label),
    ('open', name), ('close',), ('num', n). A literal's lexical form is unescaped in the
    output, so it ends at the first `"^^<`; generated lexical forms never contain that."""
    out: List[Tuple] = []
    i, n = 0, len(s)
    while i < n:
        c = s[i]
        if c == " ":
            i += 1
        elif c == "<":
            j = s.index(">", i)
            out.append(("iri", s[i + 1:j]))
            i = j + 1
        elif c == '"':
            j = s.index('"^^<', i + 1)
            k = s.index(">", j + 4)
            out.append(("lit", s[i + 1:j], s[j + 4:k]))
            i = k + 1
        elif c == ")":
            out.append(("close",))
            i += 1
        elif c == "(":
            out.append(("open", ""))
            i += 1
        elif s.startswith("_:", i):
            m = re.compile(r"_:[^\s()]*").match(s, i)  # `_:` alone: a placeholder in signatures
            out.append(("anon", m.group(0)))
            i = m.end()
        else:
            m = re.compile(r"[A-Za-z0-9]+").match(s, i)
            if not m:
                raise ValueError(f"cannot read canonical line at {i}: {s!r}")
            word = m.group(0)
            i = m.end()
            if i < n and s[i] == "(":
                out.append(("open", word))
                i += 1
            else:
                out.append(("num", word))
    return out


def parse_line(s: str) -> Node:
    toks = _tokens(s)
    stack: List[Tuple[str, List]] = [("", [])]
    for t in toks:
        if t[0] == "open":
            stack.append((t[1], []))
        elif t[0] == "close":
            name, kids = stack.pop()
            stack[-1][1].append((name, kids))
        else:
            stack[-1][1].append(t)
    assert len(stack) == 1 and len(stack[0][1]) == 1, s
    return stack[0][1][0]


def show(x) -> str:
    if x[0] == "iri":
        return f"<{x[1]}>"
    if x[0] == "lit":
        return f'"{x[1]}"^^<{x[2]}>'
    if x[0] in ("anon", "num"):
        return x[1]
    name, kids = x
    return f"{name}({' '.join(show(k) for k in kids)})"


# ---------------------------------------------------------------- normal form

UNITS = {
    "ObjectIntersectionOf": ("iri", OWL + "Thing"),
    "ObjectUnionOf": ("iri", OWL + "Nothing"),
    "DataIntersectionOf": ("iri", RDFS + "Literal"),
    "DataUnionOf": ("DataComplementOf", [("iri", RDFS + "Literal")]),
}
SETLIKE = {"ObjectOneOf", "DataOneOf"}
EQUIV = {"EquivalentClasses", "EquivalentObjectProperties", "EquivalentDataProperties", "SameIndividual"}
PAIRWISE = {"DisjointClasses", "DisjointObjectProperties", "DisjointDataProperties", "DifferentIndividuals"}


def _lit(x):
    lex, dt = x[1], x[2]
    if dt == PLAIN and "@" in lex:
        text, tag = lex.rsplit("@", 1)
        return ("lit", text, XSTRING) if tag == "" else ("lit", f"{text}@{tag.lower()}", dt)
    return x


def _norm(x):
    if x[0] == "lit":
        return _lit(x)
    if x[0] in ("iri", "anon", "num"):
        return x
    name, kids = x
    kids = [_norm(k) for k in kids]
    if name in UNITS:
        flat = []
        for k in kids:
            flat.extend(k[1] if k[0] == name else [k])
        unit = UNITS[name]
        ops = sorted({show(k): k for k in flat if k != unit}.items())
        if not ops:
            return unit
        if len(ops) == 1:
            return ops[0][1]
        return (name, [k for _, k in ops])
    if name in SETLIKE:
        return (name, [k for _, k in sorted({show(k): k for k in kids}.items())])
    if name == "DatatypeRestriction":
        pairs = sorted((show(kids[i]) + " " + show(kids[i + 1]), (kids[i], kids[i + 1]))
                       for i in range(1, len(kids) - 1, 2))
        return (name, [kids[0]] + [k for _, p in pairs for k in p])
    return (name, kids)


def _axiom(x) -> List[str]:
    """The normal-form lines of one normalized axiom (several for pairwise axioms)."""
    name, kids = x
    if name == "ObjectPropertyAssertion" and kids[0][0] == "ObjectInverseOf":
        return [show((name, [kids[0][1][0], kids[2], kids[1]]))]
    if name == "InverseObjectProperties":
        # {ObjectInverseOf(a), b} and {ObjectInverseOf(b), a} both say a = b; RDF cannot tell
        # them apart (two owl:inverseOf triples on one blank node), so pick one.
        inv = [k for k in kids if k[0] == "ObjectInverseOf" and k[1][0][0] == "iri"]
        named = [k for k in kids if k[0] == "iri"]
        if len(inv) == 1 and len(named) == 1:
            a, b = sorted([inv[0][1][0], named[0]], key=show)
            kids = [("ObjectInverseOf", [a]), b]
        return [show((name, sorted(kids, key=show)))]
    if name == "DisjointUnion":
        return [show((name, [kids[0]] + sorted(kids[1:], key=show)))]
    if name == "HasKey":
        groups = [("", sorted(g[1], key=show)) for g in kids[1:]]
        return [show((name, [kids[0]] + groups))]
    if name in PAIRWISE:
        ms = sorted({show(k) for k in kids})
        return [f"{name}({a} {b})" for i, a in enumerate(ms) for b in ms[i + 1:]] or [f"{name}({' '.join(ms)})"]
    return [show(x)]


def _renorm(line: str) -> str:
    """Normalize a line again after anonymous individuals were renamed: the order of the operands
    of order-insensitive constructors and axioms followed the old labels."""
    kind, _, rest = line.partition(" ")
    if kind not in ("axiom", "decl", "rule", "annotation"):
        return line
    x = _norm(parse_line(rest))
    if kind != "axiom":
        return f"{kind} {show(x)}"
    if x[0] in EQUIV or x[0] in PAIRWISE:
        return f"axiom {x[0]}({' '.join(sorted(show(k) for k in x[1]))})"
    return "axiom " + _axiom(x)[0]


def _canon_anon(lines: List[str]) -> List[str]:
    """Rename anonymous individuals by their neighbourhood (two rounds of colour refinement),
    so that the names do not depend on the labels the reader chose."""
    labels = sorted({m for l in lines for m in ANON.findall(l)})
    if not labels:
        return lines
    pats = {lab: re.compile(re.escape(lab) + r"(?=[\s)]|$)") for lab in labels}
    colour = {lab: "_:" for lab in labels}
    for _ in range(2):
        new: Dict[str, str] = {}
        for lab in labels:
            sig = []
            for l in lines:
                if pats[lab].search(l):
                    l2 = pats[lab].sub("_:SELF", l)
                    l2 = ANON.sub(lambda m: "_:SELF" if m.group(0) == "_:SELF" else colour.get(m.group(0), "_:"), l2)
                    sig.append(_renorm(l2))
            new[lab] = "_:" + hashlib.sha1("\n".join(sorted(sig)).encode()).hexdigest()[:12]
        colour = new
    return [_renorm(ANON.sub(lambda m: colour.get(m.group(0), m.group(0)), l)) for l in lines]


def normal(lines: List[str]) -> List[str]:
    out: List[str] = []
    classes: Dict[str, Dict[str, str]] = {}  # kind -> union-find parent

    def find(par, a):
        while par[a] != a:
            par[a] = par[par[a]]
            a = par[a]
        return a

    for line in lines:
        kind, _, rest = line.partition(" ")
        if kind not in ("axiom", "decl", "rule", "annotation"):
            out.append(line)
            continue
        x = _norm(parse_line(rest))
        if kind == "axiom" and x[0] in EQUIV:
            par = classes.setdefault(x[0], {})
            ms = [show(k) for k in x[1]]
            for m in ms:
                par.setdefault(m, m)
            for m in ms[1:]:
                ra, rb = find(par, ms[0]), find(par, m)
                if ra != rb:
                    par[max(ra, rb)] = min(ra, rb)
            continue
        if kind == "axiom":
            out.extend("axiom " + s for s in _axiom(x))
        else:
            out.append(kind + " " + show(x))
    for name, par in classes.items():
        groups: Dict[str, List[str]] = {}
        for m in par:
            groups.setdefault(find(par, m), []).append(m)
        for ms in groups.values():
            out.append(f"axiom {name}({' '.join(sorted(ms))})")
    # Duplicates go before blank nodes are coloured: an axiom and its normal form may both be in
    # the input (`r(a, _:x)` and `ObjectInverseOf(r)(_:x, a)` are one RDF triple), and a
    # duplicate would change `_:x`'s colour.
    return sorted(set(_canon_anon(sorted(set(out)))))


def diff(a: List[str], b: List[str], n: int = 4) -> str:
    sa, sb = set(a), set(b)
    only_a = sorted(sa - sb)[:n]
    only_b = sorted(sb - sa)[:n]
    return f"expected only: {only_a}; got only: {only_b}"
