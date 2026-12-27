"""Generated ontologies of any size, one family per engine or stage.

Every generator takes the number of classes or individuals and returns the axioms in functional syntax.
The names are fixed, so a size always gives the same document. Outputs grow about linearly with the size
(taxonomies have bounded depth), so that the answer itself does not explain more than linear work.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Callable, List, Tuple


def sub(a: str, b: str) -> str:
    return f"SubClassOf({a} {b})"


def some(r: str, c: str) -> str:
    return f"ObjectSomeValuesFrom({r} {c})"


def only(r: str, c: str) -> str:
    return f"ObjectAllValuesFrom({r} {c})"


def both(*cs: str) -> str:
    return f"ObjectIntersectionOf({' '.join(cs)})"


def either(*cs: str) -> str:
    return f"ObjectUnionOf({' '.join(cs)})"


def tree(n: int, name: str = ":C", branching: int = 8) -> List[str]:
    """A taxonomy of `n` classes with logarithmic depth."""
    return [sub(f"{name}{i}", f"{name}{(i - 1) // branching}") for i in range(1, n)]


def el_existentials(n: int) -> List[str]:
    """Existentials and definitions over a taxonomy (EL)."""
    out = tree(n)
    for i in range(n):
        out.append(sub(f":C{i}", some(f":r{i % 5}", f":C{(i * 7 + 1) % n}")))
        if i % 4 == 0:
            out.append(f"EquivalentClasses(:D{i} {both(f':C{i}', some(':r1', f':C{(i * 3 + 2) % n}'))})")
    return out


def el_chains(n: int) -> List[str]:
    """Part-of hierarchies of depth 8 under a transitive role and a role chain (EL)."""
    out = ["TransitiveObjectProperty(:partOf)",
           "SubObjectPropertyOf(ObjectPropertyChain(:locatedIn :partOf) :locatedIn)"]
    for i in range(n):
        if i % 8:
            out.append(sub(f":P{i}", some(":partOf", f":P{i - 1}")))
        out.append(sub(f":F{i}", some(":locatedIn", f":P{i}")))
        if i % 8 == 0:
            out.append(f"EquivalentClasses(:In{i} {some(':locatedIn', f':P{i}')})")
    return out


def el_abox(n: int) -> List[str]:
    """Individuals with types and links over a small EL TBox."""
    out = tree(64)
    out += [sub(some(":r", f":C{i}"), f":S{i}") for i in range(64)]
    for i in range(n):
        out.append(f"ClassAssertion(:C{i % 64} :a{i})")
        out.append(f"ObjectPropertyAssertion(:r :a{i} :a{(i * 5 + 1) % n})")
    return out


def wide_taxonomy(n: int) -> List[str]:
    """Classes with up to 200 superclasses, most of them not direct, and a disjunction."""
    out = []
    for i in range(n):
        if i % 200:
            out.append(sub(f":W{i}", f":W{i - 1}"))
        if i % 200 > 1:
            out.append(sub(f":W{i}", f":W{i - 2}"))
        out.append(sub(f":W{i}", either(f":U{i % 7}", f":V{i % 7}")))
    return out


def horn_functional(n: int) -> List[str]:
    """Functional and inverse roles that merge witnesses (Horn-SHIQ)."""
    out = ["FunctionalObjectProperty(:f)", "InverseObjectProperties(:f :g)", "SubObjectPropertyOf(:h :f)"]
    for i in range(n):
        out.append(sub(f":C{i}", f":Group{i % 50}"))
        out.append(sub(f":C{i}", some(":f", f":T{i % 40}")))
        out.append(sub(f":C{i}", some(":h", f":Q{i}")))
        out.append(sub(f":Q{i}", only(":g", f":R{i % 40}")))
    return out


def horn_deep(n: int) -> List[str]:
    """As `horn_functional`, but over a taxonomy, so that classes inherit witnesses that must merge."""
    out = tree(n) + ["FunctionalObjectProperty(:f)", "InverseObjectProperties(:f :g)", "SubObjectPropertyOf(:h :f)"]
    for i in range(n):
        out.append(sub(f":C{i}", some(":f", f":T{i % 40}")))
        out.append(sub(f":C{i}", some(":h", f":Q{i}")))
        out.append(sub(f":Q{i}", only(":g", f":R{i % 40}")))
    return out


def told_disjoint(n: int) -> List[str]:
    """Universals, inverse roles and disjoint siblings that saturation decides alone."""
    out = tree(n) + ["InverseObjectProperties(:r :s)"]
    for i in range(0, n - 8, 8):
        out.append(f"DisjointClasses({' '.join(f':C{i + k}' for k in range(1, 9))})")
    for i in range(n):
        out.append(sub(f":C{i}", some(":r", f":E{i}")))
        out.append(sub(f":C{i}", only(":r", f":G{i}")))
        out.append(sub(f":E{i}", only(":s", ":Root")))
    return out


def shared_fillers(n: int) -> List[str]:
    """As `told_disjoint`, but all existentials lead to the same 97 classes, which have universals back."""
    out = tree(n) + ["InverseObjectProperties(:r :s)"] + [sub(f":E{k}", only(":s", ":Root")) for k in range(97)]
    for i in range(n):
        out.append(sub(f":C{i}", some(":r", f":E{i % 97}")))
        out.append(sub(f":C{i}", only(":r", f":G{i % 97}")))
    return out


def disjunctions(n: int) -> List[str]:
    """Disjunctions with disjoint sides below existentials: a small model for every class."""
    out = tree(n) + ["DisjointClasses(:X0 :X1 :X2)"]
    for i in range(n):
        out.append(sub(f":C{i}", some(":r", f":B{i}")))
        out.append(sub(f":B{i}", either(f":X{i % 3}", both(f":Y{i}", ":X1"), ":X2")))
        out.append(sub(f":B{i}", only(":s", f":C{(i * 5 + 3) % n}")))
    return out


def case_split(n: int) -> List[str]:
    """Subsumptions that hold only by cases, so each needs a refutation."""
    out = tree(n)
    for i in range(n):
        out.append(sub(f":C{i}", either(f":L{i}", f":M{i}")))
        out.append(sub(f":L{i}", some(":r", f":K{i}")))
        out.append(sub(f":M{i}", some(":r", both(f":K{i}", f":N{i % 9}"))))
        out.append(sub(some(":r", f":K{i}"), f":Z{i}"))
    return out


def cardinalities(n: int) -> List[str]:
    """Qualified cardinalities that need several witnesses and merge others."""
    out = ["DisjointClasses(:P0 :P1 :P2 :P3)"]
    for i in range(n):
        out.append(sub(f":C{i}", f"ObjectMinCardinality(2 :r :P{i % 4})"))
        out.append(sub(f":C{i}", "ObjectMaxCardinality(3 :r)"))
        out.append(sub(f":C{i}", some(":r", either(f":P{i % 4}", f":P{(i + 1) % 4}"))))
    return out


def inherited_cardinalities(n: int) -> List[str]:
    """Taxonomies of nine classes that inherit cardinalities, more than fit together: merges."""
    out = ["DisjointClasses(:P0 :P1 :P2 :P3)"]
    for i in range(n):
        if i % 9:
            out.append(sub(f":C{i}", f":C{i - i % 9}"))
        out.append(sub(f":C{i}", f"ObjectMinCardinality(2 :r :P{i % 4})"))
        out.append(sub(f":C{i}", "ObjectMaxCardinality(3 :r)"))
        out.append(sub(f":C{i}", some(":r", either(f":P{i % 4}", f":P{(i + 1) % 4}"))))
    return out


def chain_universals(n: int) -> List[str]:
    """Universals over a transitive role along successions of witnesses, with disjunctions."""
    out = ["TransitiveObjectProperty(:partOf)",
           "SubObjectPropertyOf(ObjectPropertyChain(:locatedIn :partOf) :locatedIn)"]
    for i in range(n):
        if i % 10:
            out.append(sub(f":P{i}", some(":partOf", f":P{i - 1}")))
        else:
            out.append(sub(f":P{i}", either(f":O{i % 6}", f":O{(i + 1) % 6}")))
        out.append(sub(f":P{i}", only(":partOf", f":G{i % 10}")))
        out.append(sub(f":F{i}", both(some(":locatedIn", f":P{i}"), only(":locatedIn", f":H{i % 5}"))))
    return out


def new_witnesses(n: int) -> List[str]:
    """Successions of ten classes. A universal from a disjunct changes the witnesses, so each needs a new one."""
    out = ["TransitiveObjectProperty(:next)", sub(":A", only(":next", ":G")), sub(":B", only(":next", ":H"))]
    for i in range(n):
        out.append(sub(f":S{i}", some(":next", f":S{i + 1}") if i % 10 != 9 else ":End"))
        if i % 10 == 0:
            out.append(sub(f":S{i}", either(":A", ":B")))
    return out


def long_succession(n: int) -> List[str]:
    """One succession of `n` witnesses that a universal from a disjunct reaches: a model with `n` new nodes."""
    out = ["TransitiveObjectProperty(:next)", sub(":A", only(":next", ":G")), sub(":B", only(":next", ":H")),
           sub(":S0", either(":A", ":B"))]
    return out + [sub(f":S{i}", some(":next", f":S{i + 1}")) for i in range(n)]


def similar_classes(n: int) -> List[str]:
    """Classes with an equal shape and many told superclasses, whose models can be reused."""
    out = [sub(f":T{k}", either(f":T{k + 1}", f":U{k}")) for k in range(60)]
    for i in range(n):
        out.append(sub(f":M{i}", both(*[f":T{(i + k) % 60}" for k in range(0, 60, 6)])))
        out.append(sub(f":M{i}", some(":r", either(f":M{(i + 1) % n}", f":T{i % 60}"))))
    return out


def nominal_abox(n: int) -> List[str]:
    """Individuals with disjunctive types, a functional role and an enumeration."""
    out = ["FunctionalObjectProperty(:f)", sub(":K", either(":X", ":Y")), "DisjointClasses(:X :Y)",
           sub(":X", only(":f", ":Y")), sub(":K", some(":hasColour", ":Colour")),
           "EquivalentClasses(:Colour ObjectOneOf(:red :green :blue))", "DifferentIndividuals(:red :green :blue)"]
    for i in range(n):
        out.append(f"ClassAssertion(:K :a{i})")
        if i % 6:
            out.append(f"ObjectPropertyAssertion(:f :a{i - 1} :a{i})")
    return out


def value_lists(n: int) -> List[str]:
    """Code lists: classes defined by an enumeration, one of half the individuals and many of eight."""
    def listed(c: str, members: range) -> str:
        return f"EquivalentClasses({c} ObjectOneOf({' '.join(f':a{i}' for i in members)}))"

    out = [listed(":Codes", range(n // 2)), "ObjectPropertyRange(:code :Codes)", sub(":Coded", some(":code", ":Codes"))]
    out += [listed(f":List{i}", range(i, i + 8)) for i in range(n // 2, n, 8)]
    return out + [f"ClassAssertion(:Codes :a{i})" for i in range(0, n // 2, 2)]


def data_ranges(n: int) -> List[str]:
    """Data ranges with facets, some on the left of axioms."""
    out = ["FunctionalDataProperty(:age)"]

    def years(low: int, high: int) -> str:
        return (f'DataSomeValuesFrom(:age DatatypeRestriction(xsd:integer xsd:minInclusive "{low}"^^xsd:integer '
                f'xsd:maxInclusive "{high}"^^xsd:integer))')

    out += [sub(years(10 * k, 10 * k + 9), f":Decade{k}") for k in range(10)]
    out += [sub(f":C{i}", years(i % 90, i % 90 + 5)) for i in range(n)]
    return out


def shared_data_value(n: int) -> List[str]:
    """Classes with fourteen data ranges that one value of a functional property has to satisfy."""
    out = ["FunctionalDataProperty(:level)", sub(":Sensor", either(":Indoor", ":Outdoor"))]

    def at_least(k: int) -> str:
        return (f'DataSomeValuesFrom(:level DatatypeRestriction(xsd:integer xsd:minInclusive "{k}"^^xsd:integer '
                f'xsd:maxInclusive "{k + 40}"^^xsd:integer))')

    out += [sub(at_least(10 * k), f":Band{k}") for k in range(6)]
    for i in range(n):
        out.append(sub(f":C{i}", ":Sensor"))
        out += [sub(f":C{i}", at_least(i % 7 + 2 * j)) for j in range(14)]
    return out


def tree_merges(n: int) -> List[str]:
    """Trees of 120 classes where every node has to merge the right witnesses to keep two children."""
    out = ["SubObjectPropertyOf(:left :child)", "SubObjectPropertyOf(:right :child)",
           "InverseObjectProperties(:child :parent)", "DisjointClasses(:Odd :Even)"]
    for i in range(n):
        k = i % 120
        out.append(sub(f":N{i}", either(":Odd", ":Even")))
        out.append(sub(f":N{i}", "ObjectMaxCardinality(2 :child)"))
        for role, j in ((":left", 2 * k + 1), (":right", 2 * k + 2)):
            if j < 120 and i - k + j < n:
                out.append(sub(f":N{i}", some(role, both(f":N{i - k + j}", either(":Odd", f":Kind{j % 5}")))))
                out.append(sub(f":N{i}", some(":child", f":N{i - k + j}")))
        out.append(sub(f":N{i}", only(":parent", either(":Odd", ":Even"))))
    return out


def unsatisfiable(n: int) -> List[str]:
    """Many unsatisfiable classes, each refuted by cases over two disjunctions."""
    out = tree(n) + [f"DisjointClasses(:P{i} :Q{j})" for i in range(2) for j in range(2)]
    for i in range(n):
        out.append(sub(f":Bad{i}", both(f":C{i}", some(":r", both(f":D{i}", ":E")))))
    out += [sub(":E", either(":P0", ":P1")), sub(":E", either(":Q0", ":Q1"))]
    return out


def tableau_modules(n: int) -> List[str]:
    """Small independent modules for the tableau, each with a disjunction and an existential."""
    out = []
    for i in range(n):
        out += [sub(f":A{i}", either(f":B{i}", f":D{i}")), sub(f":B{i}", some(":r", f":E{i}")),
                sub(f":D{i}", some(":r", f":E{i}")), sub(some(":r", f":E{i}"), f":G{i}")]
    return out


def materialize_abox(n: int) -> List[str]:
    """Facts that role axioms, domains, ranges and definitions derive."""
    out = tree(40) + ["SubObjectPropertyOf(:r :s)", "InverseObjectProperties(:s :t)", "ObjectPropertyDomain(:r :C39)",
                      "ObjectPropertyRange(:s :C38)", sub(some(":t", ":C5"), ":C37"),
                      "SubObjectPropertyOf(ObjectPropertyChain(:r :q) :u)"]
    for i in range(n):
        out.append(f"ClassAssertion(:C{i % 40} :a{i})")
        out.append(f"ObjectPropertyAssertion(:r :a{i} :a{(i + 1) % n})")
        out.append(f"ObjectPropertyAssertion(:q :a{i} :a{(i + 2) % n})")
    return out


def rules_abox(n: int) -> List[str]:
    """A DL-safe rule that joins two properties."""
    v = "Variable(<urn:swrl:x>)", "Variable(<urn:swrl:y>)", "Variable(<urn:swrl:z>)"
    out = tree(20)
    out.append(f"DLSafeRule(Body(ObjectPropertyAtom(:parent {v[0]} {v[1]}) ObjectPropertyAtom(:brother {v[1]} {v[2]})) "
               f"Head(ObjectPropertyAtom(:uncle {v[0]} {v[2]})))")
    for i in range(n):
        out.append(f"ClassAssertion(:C{i % 20} :a{i})")
        if i % 3 == 0:
            out.append(f"ObjectPropertyAssertion(:parent :a{i} :a{(i + 1) % n})")
            out.append(f"ObjectPropertyAssertion(:brother :a{(i + 1) % n} :a{(i + 2) % n})")
    return out


@dataclass(frozen=True)
class Family:
    name: str
    make: Callable[[int], List[str]]
    size: int
    """The size of the larger run."""
    stage: str
    """A trace event that must appear in the larger run: the stage that the family is for."""
    args: Tuple[str, ...] = ("--classify",)
    limit: float = 1.4
    """The largest exponent allowed: work may grow like `size ** limit`."""
    known_steep: str = ""
    """Why this family grows faster than about linearly today. Its limit then only guards against worse, and
    memory and single stages are not checked. Lower the limit when the cause is fixed."""
    full_output: bool = False
    """Print the whole classification instead of its summary."""


TABLEAU = ("--strategy", "tableau-only", "--classify")
SATURATION = ("--strategy", "saturation-only", "--classify")
MATERIALIZE = ("--materialize",)

FAMILIES = [
    Family("el-existentials", el_existentials, 40000, "compact_el.parallel_el"),
    Family("el-chains", el_chains, 40000, "compact_el.parallel_el"),
    Family("el-abox", el_abox, 40000, "coupled.saturate"),
    Family("wide-taxonomy", wide_taxonomy, 8000, "taxonomy"),
    Family("horn-functional", horn_functional, 16000, "pipeline.horn"),
    Family("horn-deep", horn_deep, 8000, "pipeline.horn"),
    Family("told-disjoint", told_disjoint, 8000, "coupled.saturate"),
    Family("disjunctions", disjunctions, 8000, "coupled.per_class"),
    Family("case-split", case_split, 8000, "coupled.per_class"),
    Family("cardinalities", cardinalities, 16000, "coupled.per_class"),
    Family("inherited-cardinalities", inherited_cardinalities, 2000, "coupled.per_class"),
    Family("chain-universals", chain_universals, 6000, "coupled.shared_models"),
    Family("new-witnesses", new_witnesses, 12000, "coupled.shared_models"),
    Family("similar-classes", similar_classes, 4000, "coupled.per_class"),
    Family("data-ranges", data_ranges, 4000, "coupled.saturate"),
    Family("shared-data-value", shared_data_value, 400, "coupled.per_class"),
    Family("tree-merges", tree_merges, 4800, "coupled.shared_models"),
    Family("nominal-abox", nominal_abox, 4000, "coupled.crit_abox"),
    Family("value-lists", value_lists, 8000, "coupled.saturate", limit=2.1,
           known_steep="each member of a list looks through the whole list to see that it is on it"),
    Family("saturation-only", el_existentials, 20000, "pipeline.saturation", SATURATION),
    Family("materialize-abox", materialize_abox, 4000, "materialize.rule_free", MATERIALIZE),
    Family("shared-fillers", shared_fillers, 16000, "coupled.saturate"),
    Family("large-nominal-abox", nominal_abox, 12000, "coupled.crit_abox.round", limit=1.7,
           known_steep="each branch of the ABox search keeps a byte per individual, to come back to it"),
    Family("long-succession", long_succession, 1000, "coupled.per_class"),
    Family("unsatisfiable", unsatisfiable, 8000, "coupled.per_class"),
    Family("unsatisfiable-output", unsatisfiable, 2000, "coupled.per_class", full_output=True),
    Family("materialize-unsatisfiable", unsatisfiable, 2000, "materialize.rule_free", MATERIALIZE),
    Family("tableau-modules", tableau_modules, 8000, "pipeline.tableau", TABLEAU),
    Family("rules-abox", rules_abox, 1600, "materialize.swrl_certified", MATERIALIZE, limit=2.1,
           known_steep="every pair of individuals is a candidate for owl:sameAs"),
    # Below the size where the certified route comes first.
    Family("rules-abox-middle", rules_abox, 140, "materialize.assertions", MATERIALIZE, limit=2.0),
]


def document(family: Family, size: int) -> str:
    head = ("Prefix(:=<http://growth.test/>)\nPrefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n"
            f"Ontology(<http://growth.test/{family.name}>\n")
    return head + "\n".join(family.make(size)) + "\n)\n"
