import Sabrina.Semantics.Data.Datatypes.PatternAutomata

/-! The implemented RFC 4647 basic matcher is a regular language. This
translation lets the string sampler use the same representation for
language-range and text-pattern constraints. -/

namespace Sabrina.OWL2.Datatypes

def anyCharacter : Regex := .pred (.neg .empty)

def caseInsensitive (word : List Char) : Regex :=
  word.foldr (fun c r => .seq (.pred (.lowerASCII (.interval c c))) r) .eps

/-- Compile a basic language range using the same case folding and subtag
boundary as the datatype matcher. -/
def langRangeRegex (pat : String) : Regex :=
  let cs := pat.toList.map toLowerAscii
  if cs == ['*'] then .seq anyCharacter (.star anyCharacter)
  else if cs.isEmpty then .empty
  else .alt (caseInsensitive cs) (.seq (caseInsensitive (cs ++ ['-'])) (.star anyCharacter))

end Sabrina.OWL2.Datatypes
