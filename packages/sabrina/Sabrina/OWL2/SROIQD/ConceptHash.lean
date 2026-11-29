import Sabrina.OWL2.SROIQD.Semantics

namespace Sabrina.OWL2.SROIQD

private def indKey : Individual → String × String
  | .named a => ("", a)
  | .anonymous d l => (d, l)

def hashDataRange : DataRange → UInt64
  | .datatype s => mixHash 1 (hash s)
  | .complement d => mixHash 2 (hashDataRange d)
  | .intersection a b => mixHash 3 (mixHash (hashDataRange a) (hashDataRange b))
  | .union a b => mixHash 4 (mixHash (hashDataRange a) (hashDataRange b))
  | .oneOf ls => mixHash 5 (ls.foldl (fun h l => mixHash h (mixHash (hash l.lexical) (hash l.datatype))) 7)
  | .restriction t fs => mixHash 6 (mixHash (hash t) (fs.foldl (fun h f => mixHash h (mixHash (hash f.name) (hash f.bound.lexical))) 11))

/-- Constructor tag only, used below the hashing depth. -/
private def conceptTag : Concept → UInt64
  | .top => 1 | .bottom => 2 | .lit .. => 3 | .nom .. => 4 | .self .. => 5 | .conj .. => 6
  | .disj .. => 7 | .some .. => 8 | .all .. => 9 | .min .. => 10 | .max .. => 11
  | .dataSome .. => 12 | .dataAll .. => 13 | .dataValue .. => 14 | .dataMin .. => 15 | .dataMax .. => 16

/-- Hash the top `depth` levels of a concept. Equal concepts get equal hashes for any depth;
    hash sets resolve collisions with `DecidableEq`, so the cutoff only trades collisions for
    the cost of hashing deep concepts and their IRIs on every lookup. -/
private def hashConceptUpTo : Nat → Concept → UInt64
  | 0, c => conceptTag c
  | _ + 1, .top => 1
  | _ + 1, .bottom => 2
  | _ + 1, .lit s b => mixHash 3 (mixHash (hash s) (hash b))
  | _ + 1, .nom a b => mixHash 4 (mixHash (hash (indKey a)) (hash b))
  | _ + 1, .self r b => mixHash 5 (mixHash (hash r) (hash b))
  | d + 1, .conj a b => mixHash 6 (mixHash (hashConceptUpTo d a) (hashConceptUpTo d b))
  | d + 1, .disj a b => mixHash 7 (mixHash (hashConceptUpTo d a) (hashConceptUpTo d b))
  | d + 1, .some r c => mixHash 8 (mixHash (hash r) (hashConceptUpTo d c))
  | d + 1, .all r c => mixHash 9 (mixHash (hash r) (hashConceptUpTo d c))
  | d + 1, .min n r c => mixHash 10 (mixHash (hash n) (mixHash (hash r) (hashConceptUpTo d c)))
  | d + 1, .max n r c => mixHash 11 (mixHash (hash n) (mixHash (hash r) (hashConceptUpTo d c)))
  | _ + 1, .dataSome r d => mixHash 12 (mixHash (hash r) (hashDataRange d))
  | _ + 1, .dataAll r d => mixHash 13 (mixHash (hash r) (hashDataRange d))
  | _ + 1, .dataValue r l b => mixHash 14 (mixHash (hash r) (mixHash (hash l.lexical) (mixHash (hash l.datatype) (hash b))))
  | _ + 1, .dataMin n r d => mixHash 15 (mixHash (hash n) (mixHash (hash r) (hashDataRange d)))
  | _ + 1, .dataMax n r d => mixHash 16 (mixHash (hash n) (mixHash (hash r) (hashDataRange d)))

def hashConcept (c : Concept) : UInt64 := hashConceptUpTo 3 c

end Sabrina.OWL2.SROIQD
