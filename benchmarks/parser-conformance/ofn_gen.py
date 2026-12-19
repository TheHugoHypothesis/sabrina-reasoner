"""Random OWL 2 ontologies for parser round-trip tests, independent of SABRINA's code.

A document is an abstract syntax tree (`Doc`) that this module writes two ways:
- `write_ofn(doc, rng, noise)`: Functional-Style Syntax text. With `noise`, the text varies in
  ways that must not change the parse: whitespace, comments, prefixed names against full IRIs,
  prefix names, axiom order, axiom annotations, and the labels of anonymous individuals;
  with `shuffle`, also the order of operands of n-ary constructors (a change only `canon.normal`
  ignores).
- `expected(doc)`: the lines `sabrina-dev parse` must print for it, from the OWL 2 structural
  specification and SABRINA's documented conventions (n-ary intersections and unions folded to
  the right, a plain literal is `xsd:string`, `"x"@en` is `"x@en"^^rdf:PlainLiteral`, an
  unqualified cardinality has `owl:Thing` or `rdfs:Literal` as filler).

Features name the kinds of input a document may contain, so that inputs known to fail can be left
out (`expected_failures.json`, key `roundtrip-features`) and probed separately.
"""
from __future__ import annotations

import random
import re
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Set, Tuple

OWL = "http://www.w3.org/2002/07/owl#"
RDF = "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
RDFS = "http://www.w3.org/2000/01/rdf-schema#"
XSD = "http://www.w3.org/2001/XMLSchema#"
SWRLB = "http://www.w3.org/2003/11/swrlb#"
THING, NOTHING = OWL + "Thing", OWL + "Nothing"
LITERAL, PLAIN, XSTRING = RDFS + "Literal", RDF + "PlainLiteral", XSD + "string"

FEATURES = {
    "nary-equiv": "EquivalentClasses, EquivalentObjectProperties, EquivalentDataProperties and SameIndividual with three or more members",
    "literal-quote": 'lexical forms containing " or \\',
    "literal-cr": "lexical forms containing a carriage return",
    "literal-control": "lexical forms containing control characters other than tab, line feed and carriage return",
    "iri-trailing-dot": "IRIs whose local name ends in '.'",
    "predicate-no-ncname": "property IRIs with no NCName suffix (`…/r/3`, non-ASCII local names)",
    "anon-punct": "anonymous individuals whose labels differ only in punctuation (`_:a-b`, `_:a_b`)",
    "anon-enc-label": "anonymous individuals labelled like the RDF encoder's blank nodes (`_:enc_0`)",
    "non-ascii-iri": "non-ASCII IRIs of classes and individuals",
    "lang-case": "language tags with upper-case letters",
    "punning": "IRIs used both as a class and as an individual",
    "big-numbers": "cardinalities beyond 2^64",
    "rules": "DL-safe SWRL rules",
    "annotations": "annotation axioms",
    "anon-in-expressions": "anonymous individuals inside ObjectOneOf and ObjectHasValue",
    "inverse-in-inverse-axiom": "InverseObjectProperties whose first argument is an ObjectInverseOf",
    "iri-percent": "IRIs containing percent-encoded characters (`C%201`)",
    "space-before-paren": "whitespace between `Prefix` or `Ontology` and the opening parenthesis",
}

NAMESPACES = ["http://ex.org/onto#", "http://ex.org/dir/", "urn:test:", "https://ex.org/a/b/"]
NONASCII_NS = "https://例え.jp/ns/"
PREFIX_NAMES = ["ex", "a", "onto", "p-1", "x_y", "n.s", ""]
PNAME_LOCAL = re.compile(r"^[^\W\d][\w-]*$")
VARS = ["urn:swrl:var#x", "urn:swrl:var#y", "urn:swrl:var#z"]

STRINGS = ["", "plain", "two words", " padded ", "ünïcödé", "中文", "emoji 😀", "tab\there",
           "line\nbreak", "<tag> & amp;", "a@b", "#hash", "(parens)", "semi;colon", "%20", "x^^y",
           "]]>", "'single'"]
QUOTE_STRINGS = ['say "hi"', "back\\slash", '"', "\\"]
TYPED = {
    XSD + "integer": ["0", "01", "-5", "+7", "123456789012345678901234567890"],
    XSD + "int": ["42", "-2147483648"],
    XSD + "nonNegativeInteger": ["0", "10"],
    XSD + "decimal": ["1.50", "-0.5", ".5", "3"],
    XSD + "double": ["1E3", "-0.0", "INF", "-INF", "NaN", "1.5e-7", "0.1"],
    XSD + "float": ["1.0", "NaN", "-INF"],
    XSD + "boolean": ["true", "false", "1", "0"],
    XSD + "dateTime": ["2020-01-01T00:00:00Z", "1999-12-31T23:59:59.999+05:30"],
    XSD + "anyURI": ["http://ex.org/x?y=1&z=2", "rel/path"],
    XSD + "hexBinary": ["0FB7", ""],
    OWL + "rational": ["1/3", "-2/7"],
    XSD + "string": ["typed", ""],
    PLAIN: ["abc@en", "no tag@"],
}
DATATYPES = [XSD + "integer", XSD + "string", XSD + "decimal", XSD + "double", XSD + "boolean",
             XSD + "dateTime", LITERAL, OWL + "real", PLAIN, XSD + "nonNegativeInteger"]
LANGS = ["en", "en-gb", "de-ch-1996", "zh-hant"]
LANGS_CASE = ["EN", "en-GB", "zh-Hant-TW"]


# ---------------------------------------------------------------- the abstract syntax

@dataclass
class Doc:
    ont: Optional[str]
    ver: Optional[str]
    decls: List[Tuple[str, str]]          # (kind, iri): Class, ObjectProperty, …
    items: List[tuple]                    # axioms, annotation axioms and rules (tagged tuples)
    namespaces: List[str] = field(default_factory=list)
    features: Set[str] = field(default_factory=set)   # features the generator had on


class Gen:
    def __init__(self, rng: random.Random, features: Set[str], force: Set[str] = frozenset()):
        self.r, self.f, self.force = rng, set(features) | set(force), set(force)

    def on(self, feat: str, p: float) -> bool:
        """Whether to use feature `feat` here: never if off, often if forced, else with p."""
        if feat not in self.f:
            return False
        return self.r.random() < (0.5 if feat in self.force else p)

    # -- names
    def local(self, base: str, i: int, prop: bool) -> str:
        r = self.r
        if self.on("iri-trailing-dot", 0.05):
            return f"{base}{i}."
        if prop and self.on("predicate-no-ncname", 0.1):
            return r.choice([f"{base}/{i}", f"Ünï{base}{i}"])
        if self.on("iri-percent", 0.1):
            return f"{base}%20{i}"
        return r.choice([f"{base}{i}", f"{base}{i}", f"{base}-{i}", f"{base}_{i}", f"{base}.{i}x",
                         f"{i}{base}", f"~{base}{i}"])

    def iri(self, base: str, i: int, prop: bool = False) -> str:
        """A fresh IRI, distinct from every other entity's (no unintended punning)."""
        used = self.__dict__.setdefault("_used", set())
        while True:
            if not prop and self.on("non-ascii-iri", 0.1):
                x = NONASCII_NS + self.r.choice([f"名{base}{i}", f"Ünï{base}{i}"])
            else:
                x = self.r.choice(NAMESPACES) + self.local(base, i, prop)
            if x not in used:
                used.add(x)
                return x
            i += 100

    def doc(self) -> Doc:
        r = self.r
        n = lambda lo, hi: r.randint(lo, hi)
        self.classes = [self.iri("C", i) for i in range(n(3, 8))]
        self.ops = [self.iri("r", i, True) for i in range(n(2, 4))]
        self.dps = [self.iri("p", i, True) for i in range(n(1, 3))]
        self.aps = [self.iri("note", i, True) for i in range(n(1, 2))]
        self.dts = [self.iri("DT", i) for i in range(n(0, 1))]
        self.inds = [self.iri("ind", i) for i in range(n(2, 5))]
        if self.on("punning", 0.3):
            self.inds.append(r.choice(self.classes))
        labels = ["x1", "n2", "b3"]
        if self.on("anon-punct", 0.5):
            labels += ["a-b", "a_b", "a.b"]
        if self.on("anon-enc-label", 0.5):
            labels += ["enc_0", "enc_1"]
        self.anons = r.sample(labels, k=min(len(labels), n(0, 3)))
        for feat, must in (("anon-punct", ["a-b", "a_b"]), ("anon-enc-label", ["enc_0", "x1"])):
            if feat in self.force:
                self.anons = must + [a for a in self.anons if a not in must]
        decls = ([("Class", c) for c in self.classes] + [("ObjectProperty", p) for p in self.ops] +
                 [("DataProperty", p) for p in self.dps] + [("AnnotationProperty", p) for p in self.aps] +
                 [("Datatype", d) for d in self.dts] + [("NamedIndividual", i) for i in self.inds])
        seen, items = set(), []
        for _ in range(n(4, 30)):
            ax = self.axiom()
            key = repr(ax)
            if key not in seen:
                seen.add(key)
                items.append(ax)
        if self.on("rules", 0.4):
            items += [self.rule() for _ in range(n(1, 2))]
        if self.on("annotations", 0.5):
            items += [self.annotation() for _ in range(n(1, 4))]
        if self.force & {"anon-punct", "anon-enc-label"}:
            items.append(("a:ObjectPropertyAssertion", ("p:named", self.ops[0]),
                          ("i:anon", self.anons[0]), ("i:anon", self.anons[1])))
        ns = sorted({re.match(r"^(.*[#/:])", x).group(1) for _, x in decls})
        ont = r.choice([None, "http://ex.org/ontology", "urn:test:ont"])
        ver = r.choice([None, ont + "/v1"]) if ont else None
        return Doc(ont, ver, decls, items, ns, set(self.f))

    # -- expressions
    def ope(self):
        if self.r.random() < 0.05:
            return ("p:named", OWL + "topObjectProperty")
        p = self.r.choice(self.ops)
        return ("p:inv", p) if self.r.random() < 0.2 else ("p:named", p)

    def ind(self, allow_anon=True):
        if allow_anon and self.anons and self.r.random() < 0.25:
            return ("i:anon", self.r.choice(self.anons))
        return ("i:named", self.r.choice(self.inds))

    def lit(self):
        r = self.r
        k = r.random()
        for feat, pool in (("literal-quote", QUOTE_STRINGS), ("literal-cr", ["cr\rhere", "\r"]),
                           ("literal-control", ["\x01ctl", "bell\x07"])):
            if feat in self.force and r.random() < 0.3:
                return ("l:plain", r.choice(pool))
        if k < 0.35:
            pool = STRINGS + (QUOTE_STRINGS if self.on("literal-quote", 0.3) else [])
            if self.on("literal-cr", 0.2):
                pool = pool + ["cr\rhere"]
            if self.on("literal-control", 0.2):
                pool = pool + ["\x01ctl", "bell\x07"]
            return ("l:plain", r.choice(pool))
        if k < 0.5:
            tags = LANGS + (LANGS_CASE if self.on("lang-case", 0.5) else [])
            return ("l:lang", r.choice(STRINGS[1:8]), r.choice(tags))
        if self.dts and r.random() < 0.1:
            return ("l:typed", "user value", r.choice(self.dts))
        dt = r.choice(sorted(TYPED))
        return ("l:typed", r.choice(TYPED[dt]), dt)

    def num(self):
        if self.on("big-numbers", 0.1):
            return 2 ** 70 + self.r.randint(0, 9)
        return self.r.choice([0, 1, 2, 3])

    def dr(self, d: int):
        r = self.r
        if d <= 0 or r.random() < 0.5:
            pool = DATATYPES + self.dts
            return ("d:dt", r.choice(pool))
        k = r.choice(["not", "and", "or", "oneof", "restr", "restr"])
        if k == "not":
            return ("d:not", self.dr(d - 1))
        if k in ("and", "or"):
            return ("d:" + k, [self.dr(d - 1) for _ in range(r.randint(2, 3))])
        if k == "oneof":
            return ("d:oneof", [self.lit() for _ in range(r.randint(1, 3))])
        if r.random() < 0.6:
            facets = [(XSD + "minInclusive", ("l:typed", "1", XSD + "integer")),
                      (XSD + "maxExclusive", ("l:typed", "10", XSD + "integer"))]
            return ("d:restr", XSD + "integer", r.sample(facets, r.randint(1, 2)))
        facets = [(XSD + "minLength", ("l:typed", "2", XSD + "nonNegativeInteger")),
                  (XSD + "pattern", ("l:plain", "[a-z]+"))]
        return ("d:restr", XSD + "string", r.sample(facets, r.randint(1, 2)))

    def ce(self, d: int):
        r = self.r
        if d <= 0 or r.random() < 0.35:
            x = r.random()
            return ("c:named", THING if x < 0.04 else NOTHING if x < 0.06 else r.choice(self.classes))
        k = r.choice(["not", "and", "or", "oneof", "some", "all", "value", "self", "min", "max",
                      "exact", "dsome", "dall", "dvalue", "dmin", "dmax", "dexact"])
        if k == "not":
            return ("c:not", self.ce(d - 1))
        if k in ("and", "or"):
            return ("c:" + k, [self.ce(d - 1) for _ in range(r.randint(2, 4))])
        if k == "oneof":
            anon = self.on("anon-in-expressions", 0.3)
            return ("c:oneof", [self.ind(anon) for _ in range(r.randint(1, 3))])
        if k in ("some", "all"):
            return ("c:" + k, self.ope(), self.ce(d - 1))
        if k == "value":
            return ("c:value", self.ope(), self.ind(self.on("anon-in-expressions", 0.3)))
        if k == "self":
            return ("c:self", self.ope())
        if k in ("min", "max", "exact"):
            return ("c:" + k, self.num(), self.ope(), self.ce(d - 1) if r.random() < 0.7 else None)
        dp = r.choice(self.dps)
        if k in ("dsome", "dall"):
            return ("c:" + k, dp, self.dr(d - 1))
        if k == "dvalue":
            return ("c:dvalue", dp, self.lit())
        return ("c:" + k, self.num(), dp, self.dr(d - 1) if r.random() < 0.7 else None)

    def axiom(self):
        r = self.r
        ce = lambda: self.ce(r.randint(0, 3))
        nary = lambda: r.randint(2, 4) if self.on("nary-equiv", 0.4) else 2
        k = r.choice(["SubClassOf"] * 6 + ["EquivalentClasses", "DisjointClasses", "DisjointUnion",
                      "SubObjectPropertyOf", "SubObjectPropertyOfChain", "EquivalentObjectProperties",
                      "DisjointObjectProperties", "InverseObjectProperties", "ObjectPropertyDomain",
                      "ObjectPropertyRange", "FunctionalObjectProperty", "InverseFunctionalObjectProperty",
                      "ReflexiveObjectProperty", "IrreflexiveObjectProperty", "SymmetricObjectProperty",
                      "AsymmetricObjectProperty", "TransitiveObjectProperty", "SubDataPropertyOf",
                      "EquivalentDataProperties", "DisjointDataProperties", "DataPropertyDomain",
                      "DataPropertyRange", "FunctionalDataProperty", "DatatypeDefinition", "HasKey",
                      "SameIndividual", "DifferentIndividuals"] + ["ClassAssertion"] * 4 +
                     ["ObjectPropertyAssertion"] * 3 + ["NegativeObjectPropertyAssertion"] +
                     ["DataPropertyAssertion"] * 3 + ["NegativeDataPropertyAssertion"])
        if "inverse-in-inverse-axiom" in self.force and r.random() < 0.15:
            k = "InverseObjectProperties"
        t = "a:" + k
        if k == "SubClassOf":
            return (t, ce(), ce())
        if k == "EquivalentClasses":
            return (t, [ce() for _ in range(nary())])
        if k == "DisjointClasses":
            return (t, [ce() for _ in range(r.randint(2, 4))])
        if k == "DisjointUnion":
            return (t, r.choice(self.classes), [ce() for _ in range(r.randint(2, 3))])
        if k == "InverseObjectProperties":
            if self.on("inverse-in-inverse-axiom", 0.5):
                # Not ObjectInverseOf(p) with p itself: a tautology RDF cannot write (the two
                # owl:inverseOf triples coincide).
                p1 = r.choice(self.ops)
                p2 = self.ope()
                if p2 == ("p:named", p1):
                    p2 = ("p:inv", p1)
                return (t, ("p:inv", p1), p2)
            return (t, ("p:named", r.choice(self.ops)), ("p:named", r.choice(self.ops)))
        if k == "SubObjectPropertyOf":
            return (t, self.ope(), self.ope())
        if k == "SubObjectPropertyOfChain":
            return (t, [self.ope() for _ in range(r.randint(2, 3))], self.ope())
        if k == "EquivalentObjectProperties":
            return (t, [self.ope() for _ in range(nary())])
        if k == "DisjointObjectProperties":
            return (t, [self.ope() for _ in range(r.randint(2, 3))])
        if k in ("ObjectPropertyDomain", "ObjectPropertyRange"):
            return (t, self.ope(), ce())
        if k.endswith("ObjectProperty"):
            return (t, self.ope())
        if k == "SubDataPropertyOf":
            return (t, r.choice(self.dps), r.choice(self.dps))
        if k == "EquivalentDataProperties":
            return (t, [r.choice(self.dps) for _ in range(nary())])
        if k == "DisjointDataProperties":
            return (t, [r.choice(self.dps) for _ in range(r.randint(2, 3))])
        if k == "DataPropertyDomain":
            return (t, r.choice(self.dps), ce())
        if k == "DataPropertyRange":
            return (t, r.choice(self.dps), self.dr(2))
        if k == "FunctionalDataProperty":
            return (t, r.choice(self.dps))
        if k == "DatatypeDefinition":
            if not self.dts:
                return (t[:2] + "FunctionalDataProperty", r.choice(self.dps))
            return (t, r.choice(self.dts), self.dr(2))
        if k == "HasKey":
            os_ = [self.ope() for _ in range(r.randint(0, 2))]
            ds = [r.choice(self.dps) for _ in range(r.randint(0 if os_ else 1, 2))]
            return (t, ce(), os_, ds)
        if k == "SameIndividual":
            return (t, [self.ind() for _ in range(nary())])
        if k == "DifferentIndividuals":
            return (t, [self.ind() for _ in range(r.randint(2, 4))])
        if k == "ClassAssertion":
            return (t, ce(), self.ind())
        if k in ("ObjectPropertyAssertion", "NegativeObjectPropertyAssertion"):
            return (t, self.ope(), self.ind(), self.ind())
        return (t, r.choice(self.dps), self.ind(), self.lit())

    def rule(self):
        r = self.r
        x, y, z = VARS
        body = [("s:class", self.ce(1), ("v", x))]
        bound = {x}
        if r.random() < 0.6:
            body.append(("s:op", self.ope(), ("v", x), ("v", y)))
            bound.add(y)
        if r.random() < 0.5:
            body.append(("s:dp", r.choice(self.dps), ("v", x), ("v", z)))
            body.append(("s:builtin", SWRLB + r.choice(["greaterThan", "lessThanOrEqual", "equal"]),
                         [("v", z), ("l:typed", "5", XSD + "integer")]))
            if r.random() < 0.5:
                body.append(("s:range", ("d:dt", XSD + "integer"), ("v", z)))
        if y in bound and r.random() < 0.3:
            body.append(r.choice([("s:same", ("v", x), ("v", y)), ("s:diff", ("v", x), ("v", y))]))
        head = [("s:class", ("c:named", r.choice(self.classes)), ("v", x))]
        if y in bound and r.random() < 0.5:
            head.append(("s:op", self.ope(), ("v", y), self.ind(False)))
        return ("r:rule", body, head)

    def annotation(self):
        r = self.r
        ap = r.choice(self.aps)
        k = r.choice(["assert", "assert", "assert", "sub", "domain", "range"])
        if k == "assert":
            subj = ("i:anon", r.choice(self.anons)) if self.anons and r.random() < 0.2 else ("iri", r.choice(self.classes))
            v = r.random()
            val = self.lit() if v < 0.6 else ("iri", r.choice(self.classes)) if v < 0.85 or not self.anons \
                else ("i:anon", r.choice(self.anons))
            return ("n:assert", ap, subj, val)
        if k == "sub":
            return ("n:sub", ap, r.choice(self.aps))
        return ("n:" + k, ap, r.choice(self.classes))


# ---------------------------------------------------------------- expected canonical lines

def c_iri(i): return f"<{i}>"


def one_line(s: str) -> str:
    """A lexical form as `sabrina-dev parse` prints it: quoted as Functional-Style Syntax does
    (`"` and `\\` escaped), then `\\`, line feed and carriage return escaped to keep one line."""
    s = s.replace("\\", "\\\\").replace('"', '\\"')
    return s.replace("\\", "\\\\").replace("\n", "\\n").replace("\r", "\\r")


def c_lit(l):
    lex = one_line(l[1])
    if l[0] == "l:plain":
        return f'"{lex}"^^<{XSTRING}>'
    if l[0] == "l:lang":
        return f'"{lex}@{l[2]}"^^<{PLAIN}>'
    return f'"{lex}"^^<{l[2]}>'


def c_ind(i): return c_iri(i[1]) if i[0] == "i:named" else f"_:{i[1]}"


def c_ope(p): return c_iri(p[1]) if p[0] == "p:named" else f"ObjectInverseOf({c_iri(p[1])})"


def c_fold(name, xs, f):
    xs = list(xs)
    return f(xs[0]) if len(xs) == 1 else f"{name}({f(xs[0])} {c_fold(name, xs[1:], f)})"


def c_dr(d):
    t = d[0]
    if t == "d:dt": return c_iri(d[1])
    if t == "d:not": return f"DataComplementOf({c_dr(d[1])})"
    if t == "d:and": return c_fold("DataIntersectionOf", d[1], c_dr)
    if t == "d:or": return c_fold("DataUnionOf", d[1], c_dr)
    if t == "d:oneof": return f"DataOneOf({' '.join(c_lit(l) for l in d[1])})"
    return f"DatatypeRestriction({c_iri(d[1])} {' '.join(c_iri(f) + ' ' + c_lit(l) for f, l in d[2])})"


CARD = {"min": "Min", "max": "Max", "exact": "Exact"}


def c_ce(c):
    t = c[0][2:]
    if t == "named": return c_iri(c[1])
    if t == "not": return f"ObjectComplementOf({c_ce(c[1])})"
    if t == "and": return c_fold("ObjectIntersectionOf", c[1], c_ce)
    if t == "or": return c_fold("ObjectUnionOf", c[1], c_ce)
    if t == "oneof": return f"ObjectOneOf({' '.join(c_ind(i) for i in c[1])})"
    if t == "some": return f"ObjectSomeValuesFrom({c_ope(c[1])} {c_ce(c[2])})"
    if t == "all": return f"ObjectAllValuesFrom({c_ope(c[1])} {c_ce(c[2])})"
    if t == "value": return f"ObjectHasValue({c_ope(c[1])} {c_ind(c[2])})"
    if t == "self": return f"ObjectHasSelf({c_ope(c[1])})"
    if t in CARD:
        filler = c_ce(c[3]) if c[3] is not None else c_iri(THING)
        return f"Object{CARD[t]}Cardinality({c[1]} {c_ope(c[2])} {filler})"
    if t == "dsome": return f"DataSomeValuesFrom({c_iri(c[1])} {c_dr(c[2])})"
    if t == "dall": return f"DataAllValuesFrom({c_iri(c[1])} {c_dr(c[2])})"
    if t == "dvalue": return f"DataHasValue({c_iri(c[1])} {c_lit(c[2])})"
    filler = c_dr(c[3]) if c[3] is not None else c_iri(LITERAL)
    return f"Data{CARD[t[1:]]}Cardinality({c[1]} {c_iri(c[2])} {filler})"


def c_arg(a):
    if a[0] == "v": return f"Variable({c_iri(a[1])})"
    if a[0].startswith("i:"): return c_ind(a)
    return c_lit(a)


def c_atom(a):
    t = a[0]
    if t == "s:class": return f"ClassAtom({c_ce(a[1])} {c_arg(a[2])})"
    if t == "s:range": return f"DataRangeAtom({c_dr(a[1])} {c_arg(a[2])})"
    if t == "s:op": return f"ObjectPropertyAtom({c_ope(a[1])} {c_arg(a[2])} {c_arg(a[3])})"
    if t == "s:dp": return f"DataPropertyAtom({c_iri(a[1])} {c_arg(a[2])} {c_arg(a[3])})"
    if t == "s:same": return f"SameIndividualAtom({c_arg(a[1])} {c_arg(a[2])})"
    if t == "s:diff": return f"DifferentIndividualsAtom({c_arg(a[1])} {c_arg(a[2])})"
    return f"BuiltInAtom({c_iri(a[1])} {' '.join(c_arg(x) for x in a[2])})"


def c_aval(v):
    if v[0] == "iri": return c_iri(v[1])
    if v[0] == "i:anon": return f"_:{v[1]}"
    return c_lit(v)


def c_item(it) -> str:
    t = it[0]
    if t == "r:rule":
        return f"rule DLSafeRule(Body({' '.join(c_atom(a) for a in it[1])}) Head({' '.join(c_atom(a) for a in it[2])}))"
    if t.startswith("n:"):
        k = t[2:]
        if k == "assert":
            return f"annotation AnnotationAssertion({c_iri(it[1])} {c_aval(it[2])} {c_aval(it[3])})"
        name = {"sub": "SubAnnotationPropertyOf", "domain": "AnnotationPropertyDomain", "range": "AnnotationPropertyRange"}[k]
        return f"annotation {name}({c_iri(it[1])} {c_iri(it[2])})"
    k = t[2:]
    a = it[1:]
    if k == "SubClassOf": body = f"{c_ce(a[0])} {c_ce(a[1])}"
    elif k in ("EquivalentClasses", "DisjointClasses"): body = " ".join(c_ce(x) for x in a[0])
    elif k == "DisjointUnion": body = c_iri(a[0]) + " " + " ".join(c_ce(x) for x in a[1])
    elif k in ("SubObjectPropertyOf", "InverseObjectProperties"): body = f"{c_ope(a[0])} {c_ope(a[1])}"
    elif k == "SubObjectPropertyOfChain":
        return f"axiom SubObjectPropertyOf(ObjectPropertyChain({' '.join(c_ope(x) for x in a[0])}) {c_ope(a[1])})"
    elif k in ("EquivalentObjectProperties", "DisjointObjectProperties"): body = " ".join(c_ope(x) for x in a[0])
    elif k in ("ObjectPropertyDomain", "ObjectPropertyRange"): body = f"{c_ope(a[0])} {c_ce(a[1])}"
    elif k.endswith("ObjectProperty"): body = c_ope(a[0])
    elif k == "SubDataPropertyOf": body = f"{c_iri(a[0])} {c_iri(a[1])}"
    elif k in ("EquivalentDataProperties", "DisjointDataProperties"): body = " ".join(c_iri(x) for x in a[0])
    elif k == "DataPropertyDomain": body = f"{c_iri(a[0])} {c_ce(a[1])}"
    elif k in ("DataPropertyRange", "DatatypeDefinition"): body = f"{c_iri(a[0])} {c_dr(a[1])}"
    elif k == "FunctionalDataProperty": body = c_iri(a[0])
    elif k == "HasKey":
        body = f"{c_ce(a[0])} ({' '.join(c_ope(x) for x in a[1])}) ({' '.join(c_iri(x) for x in a[2])})"
    elif k in ("SameIndividual", "DifferentIndividuals"): body = " ".join(c_ind(x) for x in a[0])
    elif k == "ClassAssertion": body = f"{c_ce(a[0])} {c_ind(a[1])}"
    elif k in ("ObjectPropertyAssertion", "NegativeObjectPropertyAssertion"):
        body = f"{c_ope(a[0])} {c_ind(a[1])} {c_ind(a[2])}"
    else: body = f"{c_iri(a[0])} {c_ind(a[1])} {c_lit(a[2])}"
    return f"axiom {k}({body})"


def expected(doc: Doc, annotations: bool = True) -> List[str]:
    hdr = ([f"ontology <{doc.ont}>"] if doc.ont else []) + ([f"version <{doc.ver}>"] if doc.ver else [])
    body = [f"decl Declaration({k}({c_iri(i)}))" for k, i in doc.decls]
    body += [c_item(it) for it in doc.items if annotations or not it[0].startswith("n:")]
    return hdr + sorted(set(body)) + ["unmapped 0"]


# ---------------------------------------------------------------- writing OFN text

class Writer:
    """Token stream for one document. `noise` varies the surface syntax; `shuffle` varies the
    order of operands of n-ary constructors; `rename` maps anonymous individual labels."""

    def __init__(self, doc: Doc, rng: random.Random, noise: bool, shuffle: bool, rename: Dict[str, str],
                 declare: bool = False):
        self.r, self.noise, self.shuffle, self.rename = rng, noise, shuffle, rename
        self.prefixes: Dict[str, str] = {}
        if noise or declare:
            names = rng.sample(PREFIX_NAMES, k=min(len(PREFIX_NAMES), len(doc.namespaces)))
            for ns, p in zip(doc.namespaces, names):
                if rng.random() < 0.8:
                    self.prefixes[ns] = p
            if rng.random() < 0.5:
                self.prefixes[XSD] = "xsd"
        self.toks: List[str] = []

    def t(self, *xs): self.toks.extend(xs)

    def iri(self, i: str):
        if self.noise and self.r.random() < 0.7:
            for ns, p in sorted(self.prefixes.items(), key=lambda kv: -len(kv[0])):
                loc = i[len(ns):]
                if i.startswith(ns) and PNAME_LOCAL.match(loc) and not loc.endswith("."):
                    self.t(f"{p}:{loc}")
                    return
        self.t(f"<{i}>")

    def order(self, xs):
        xs = list(xs)
        if self.shuffle:
            self.r.shuffle(xs)
        return xs

    def lit(self, l):
        esc = l[1].replace("\\", "\\\\").replace('"', '\\"')
        if l[0] == "l:plain":
            self.t(f'"{esc}"')
        elif l[0] == "l:lang":
            self.t(f'"{esc}"@{l[2]}')
        else:
            self.toks.append(f'"{esc}"^^')
            self.iri(l[2])
            self.toks[-2:] = [self.toks[-2] + self.toks[-1]]

    def ind(self, i):
        if i[0] == "i:named":
            self.iri(i[1])
        else:
            self.t("_:" + self.rename.get(i[1], i[1]))

    def ope(self, p):
        if p[0] == "p:named":
            self.iri(p[1])
        else:
            self.t("ObjectInverseOf", "("); self.iri(p[1]); self.t(")")

    def call(self, name, f):
        self.t(name, "("); f(); self.t(")")

    def dr(self, d):
        t = d[0]
        if t == "d:dt": self.iri(d[1])
        elif t == "d:not": self.call("DataComplementOf", lambda: self.dr(d[1]))
        elif t in ("d:and", "d:or"):
            self.call("DataIntersectionOf" if t == "d:and" else "DataUnionOf",
                      lambda: [self.dr(x) for x in self.order(d[1])])
        elif t == "d:oneof": self.call("DataOneOf", lambda: [self.lit(l) for l in self.order(d[1])])
        else:
            def body():
                self.iri(d[1])
                for f, l in self.order(d[2]):
                    self.iri(f); self.lit(l)
            self.call("DatatypeRestriction", body)

    def ce(self, c):
        t = c[0][2:]
        if t == "named": return self.iri(c[1])
        if t == "not": return self.call("ObjectComplementOf", lambda: self.ce(c[1]))
        if t in ("and", "or"):
            return self.call("ObjectIntersectionOf" if t == "and" else "ObjectUnionOf",
                             lambda: [self.ce(x) for x in self.order(c[1])])
        if t == "oneof": return self.call("ObjectOneOf", lambda: [self.ind(i) for i in self.order(c[1])])
        if t in ("some", "all"):
            return self.call("ObjectSomeValuesFrom" if t == "some" else "ObjectAllValuesFrom",
                             lambda: (self.ope(c[1]), self.ce(c[2])))
        if t == "value": return self.call("ObjectHasValue", lambda: (self.ope(c[1]), self.ind(c[2])))
        if t == "self": return self.call("ObjectHasSelf", lambda: self.ope(c[1]))
        if t in CARD:
            return self.call(f"Object{CARD[t]}Cardinality",
                             lambda: (self.t(str(c[1])), self.ope(c[2]), c[3] is not None and self.ce(c[3])))
        if t in ("dsome", "dall"):
            return self.call("DataSomeValuesFrom" if t == "dsome" else "DataAllValuesFrom",
                             lambda: (self.iri(c[1]), self.dr(c[2])))
        if t == "dvalue": return self.call("DataHasValue", lambda: (self.iri(c[1]), self.lit(c[2])))
        return self.call(f"Data{CARD[t[1:]]}Cardinality",
                         lambda: (self.t(str(c[1])), self.iri(c[2]), c[3] is not None and self.dr(c[3])))

    def annots(self):
        """Axiom annotations, which the parse must ignore."""
        if self.noise and self.r.random() < 0.15:
            def one(depth):
                self.t("Annotation", "(")
                if depth and self.r.random() < 0.3:
                    one(depth - 1)
                self.iri(RDFS + "comment"); self.lit(("l:plain", "an (annotation)"))
                self.t(")")
            one(1)

    def arg(self, a):
        if a[0] == "v": self.call("Variable", lambda: self.iri(a[1]))
        elif a[0].startswith("i:"): self.ind(a)
        else: self.lit(a)

    def atom(self, a):
        t = a[0]
        if t == "s:class": self.call("ClassAtom", lambda: (self.ce(a[1]), self.arg(a[2])))
        elif t == "s:range": self.call("DataRangeAtom", lambda: (self.dr(a[1]), self.arg(a[2])))
        elif t == "s:op": self.call("ObjectPropertyAtom", lambda: (self.ope(a[1]), self.arg(a[2]), self.arg(a[3])))
        elif t == "s:dp": self.call("DataPropertyAtom", lambda: (self.iri(a[1]), self.arg(a[2]), self.arg(a[3])))
        elif t == "s:same": self.call("SameIndividualAtom", lambda: (self.arg(a[1]), self.arg(a[2])))
        elif t == "s:diff": self.call("DifferentIndividualsAtom", lambda: (self.arg(a[1]), self.arg(a[2])))
        else: self.call("BuiltInAtom", lambda: (self.iri(a[1]), [self.arg(x) for x in a[2]]))

    def aval(self, v):
        if v[0] == "iri": self.iri(v[1])
        elif v[0] == "i:anon": self.ind(v)
        else: self.lit(v)

    def item(self, it):
        t = it[0]
        if t == "r:rule":
            def body():
                self.annots()
                self.call("Body", lambda: [self.atom(a) for a in it[1]])
                self.call("Head", lambda: [self.atom(a) for a in it[2]])
            return self.call("DLSafeRule", body)
        if t.startswith("n:"):
            k = t[2:]
            name = {"assert": "AnnotationAssertion", "sub": "SubAnnotationPropertyOf",
                    "domain": "AnnotationPropertyDomain", "range": "AnnotationPropertyRange"}[k]
            def body():
                self.annots(); self.iri(it[1])
                if k == "assert":
                    self.aval(it[2]); self.aval(it[3])
                else:
                    self.iri(it[2])
            return self.call(name, body)
        k, a = t[2:], it[1:]
        if k == "SubObjectPropertyOfChain":
            return self.call("SubObjectPropertyOf", lambda: (
                self.annots(), self.call("ObjectPropertyChain", lambda: [self.ope(x) for x in a[0]]), self.ope(a[1])))

        def body():
            self.annots()
            if k == "SubClassOf": self.ce(a[0]); self.ce(a[1])
            elif k in ("EquivalentClasses", "DisjointClasses"): [self.ce(x) for x in self.order(a[0])]
            elif k == "DisjointUnion": self.iri(a[0]); [self.ce(x) for x in self.order(a[1])]
            elif k in ("SubObjectPropertyOf", "InverseObjectProperties"): self.ope(a[0]); self.ope(a[1])
            elif k in ("EquivalentObjectProperties", "DisjointObjectProperties"): [self.ope(x) for x in self.order(a[0])]
            elif k in ("ObjectPropertyDomain", "ObjectPropertyRange"): self.ope(a[0]); self.ce(a[1])
            elif k.endswith("ObjectProperty"): self.ope(a[0])
            elif k == "SubDataPropertyOf": self.iri(a[0]); self.iri(a[1])
            elif k in ("EquivalentDataProperties", "DisjointDataProperties"): [self.iri(x) for x in self.order(a[0])]
            elif k == "DataPropertyDomain": self.iri(a[0]); self.ce(a[1])
            elif k in ("DataPropertyRange", "DatatypeDefinition"): self.iri(a[0]); self.dr(a[1])
            elif k == "FunctionalDataProperty": self.iri(a[0])
            elif k == "HasKey":
                self.ce(a[0])
                self.t("("); [self.ope(x) for x in self.order(a[1])]; self.t(")")
                self.t("("); [self.iri(x) for x in self.order(a[2])]; self.t(")")
            elif k in ("SameIndividual", "DifferentIndividuals"): [self.ind(x) for x in self.order(a[0])]
            elif k == "ClassAssertion": self.ce(a[0]); self.ind(a[1])
            elif k in ("ObjectPropertyAssertion", "NegativeObjectPropertyAssertion"):
                self.ope(a[0]); self.ind(a[1]); self.ind(a[2])
            else: self.iri(a[0]); self.ind(a[1]); self.lit(a[2])
        self.call(k, body)

    def sep(self) -> str:
        if not self.noise:
            return " "  # only where a separator is needed (see write_ofn)
        x = self.r.random()
        if x < 0.75: return " "
        if x < 0.85: return self.r.choice(["\n", "\t", "  ", "\r\n", "\n    "])
        if x < 0.9: return "\n# a comment ( ) \" _:x <iri>\n"
        return ""  # no space: only between tokens that do not need one (checked in join)


def _needs_space(a: str, b: str) -> bool:
    word = lambda s: s and (s[0].isalnum() or s[0] in "_:~%.-" or ord(s[0]) > 127)
    wordend = lambda s: s and (s[-1].isalnum() or s[-1] in "_:~%.-#/" or ord(s[-1]) > 127)
    return (wordend(a) and word(b)) or (a.endswith('"') and b[0] in "^@") or a.endswith("^^")


def write_ofn(doc: Doc, rng: random.Random, noise: bool = False, shuffle: bool = False,
              rename: Optional[Dict[str, str]] = None, declare_prefixes: bool = False) -> str:
    """`declare_prefixes` declares prefixes without using them, so that the document's prefix
    map reaches the writers (which abbreviate with it)."""
    w = Writer(doc, rng, noise, shuffle, rename or {}, declare_prefixes)
    head_space = noise and "space-before-paren" in doc.features
    pfx = "".join((f"Prefix ( {p}: = <{ns}> )\n" if head_space and rng.random() < 0.5 else f"Prefix({p}:=<{ns}>)\n")
                  for ns, p in sorted(w.prefixes.items(), key=lambda kv: kv[1]))
    w.t("Ontology", "(")
    if doc.ont:
        w.iri(doc.ont)
        if doc.ver:
            w.iri(doc.ver)
    if noise and rng.random() < 0.3:
        w.t("Annotation", "("); w.iri(RDFS + "label"); w.lit(("l:plain", "ontology annotation")); w.t(")")
    decls = list(doc.decls)
    items = list(doc.items)
    if noise:
        rng.shuffle(decls); rng.shuffle(items)
    entries = [("d", d) for d in decls] + [("i", it) for it in items]
    if noise:
        rng.shuffle(entries)
    for kind, x in entries:
        if kind == "d":
            w.t("Declaration", "("); w.annots(); w.t(x[0], "("); w.iri(x[1]); w.t(")", ")")
        else:
            w.item(x)
    w.t(")")
    out = []
    for i, tok in enumerate(w.toks):
        if i:
            prev = w.toks[i - 1]
            if not noise:
                s = " " if _needs_space(prev, tok) or (prev != "(" and tok not in ("(", ")")) else ""
            elif i == 1 and not head_space:
                s = ""  # `Ontology(`: see the `space-before-paren` feature
            else:
                s = w.sep()
                if s == "" and _needs_space(prev, tok):
                    s = " "
            out.append(s)
        out.append(tok)
    return pfx + "".join(out) + "\n"


# ---------------------------------------------------------------- shrinking

def _smaller(x, doc_classes):
    """Single-site simplifications of an expression node (class expression, data range, literal)."""
    t = x[0] if isinstance(x, tuple) and x and isinstance(x[0], str) else None
    if t and t.startswith("c:") and t != "c:named":
        yield ("c:named", doc_classes[0])
        for k in x[1:]:
            if isinstance(k, tuple) and k and isinstance(k[0], str) and k[0].startswith("c:"):
                yield k
            if isinstance(k, list):
                for kk in k:
                    if isinstance(kk, tuple) and kk[0].startswith("c:"):
                        yield kk
                if len(k) > 2:
                    for i in range(len(k)):
                        yield (x[:x.index(k)] + (k[:i] + k[i + 1:],) + x[x.index(k) + 1:])
    if t and t.startswith("d:") and t != "d:dt":
        yield ("d:dt", XSD + "integer")
    if t == "l:typed" and x[1] != "1":
        yield ("l:plain", "a")


def rewrites(x, doc_classes):
    """All trees obtained from `x` by one simplification at one position."""
    yield from _smaller(x, doc_classes)
    if isinstance(x, tuple):
        for i, k in enumerate(x):
            if isinstance(k, (tuple, list)):
                for k2 in rewrites(k, doc_classes):
                    yield x[:i] + (k2,) + x[i + 1:]
    elif isinstance(x, list):
        for i, k in enumerate(x):
            for k2 in rewrites(k, doc_classes):
                yield x[:i] + [k2] + x[i + 1:]


def used_iris(doc: Doc) -> Set[str]:
    out: Set[str] = set()

    def walk(x):
        if isinstance(x, str):
            out.add(x)
        elif isinstance(x, (tuple, list)):
            for k in x:
                walk(k)
    walk(doc.items)
    return out
