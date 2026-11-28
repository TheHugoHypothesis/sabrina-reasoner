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

def hashConcept : Concept → UInt64
  | .top => 1
  | .bottom => 2
  | .lit s b => mixHash 3 (mixHash (hash s) (hash b))
  | .nom a b => mixHash 4 (mixHash (hash (indKey a)) (hash b))
  | .self r b => mixHash 5 (mixHash (hash r) (hash b))
  | .conj a b => mixHash 6 (mixHash (hashConcept a) (hashConcept b))
  | .disj a b => mixHash 7 (mixHash (hashConcept a) (hashConcept b))
  | .some r c => mixHash 8 (mixHash (hash r) (hashConcept c))
  | .all r c => mixHash 9 (mixHash (hash r) (hashConcept c))
  | .min n r c => mixHash 10 (mixHash (hash n) (mixHash (hash r) (hashConcept c)))
  | .max n r c => mixHash 11 (mixHash (hash n) (mixHash (hash r) (hashConcept c)))
  | .dataSome r d => mixHash 12 (mixHash (hash r) (hashDataRange d))
  | .dataAll r d => mixHash 13 (mixHash (hash r) (hashDataRange d))
  | .dataValue r l b => mixHash 14 (mixHash (hash r) (mixHash (hash l.lexical) (mixHash (hash l.datatype) (hash b))))
  | .dataMin n r d => mixHash 15 (mixHash (hash n) (mixHash (hash r) (hashDataRange d)))
  | .dataMax n r d => mixHash 16 (mixHash (hash n) (mixHash (hash r) (hashDataRange d)))

end Sabrina.OWL2.SROIQD
