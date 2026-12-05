import Sabrina.Frontend.IO.RDF.OWLMapping
import Sabrina.Frontend.IO.RDF.StreamingXML
import SabrinaTests.StreamingRDFXMLTests

open Sabrina.OWL2.RDF.OWLMapping
open Sabrina.OWL2.RDF.StreamingXML
open SabrinaTests.StreamingRDFXML

def checkFile (path : String) : IO Bool := do
  let txt ← IO.FS.readFile (System.FilePath.mk path)
  let t0 ← IO.monoMsNow
  let refRes := parseDocumentAuto txt false
  let t1 ← IO.monoMsNow
  let fastNoAnnRes := parseDocumentAutoFast txt false false
  let t2 ← IO.monoMsNow
  let fastAnnRes := parseDocumentAutoFast txt false true
  let t3 ← IO.monoMsNow
  match refRes, fastNoAnnRes, fastAnnRes with
  | .ok ref, .ok fastNoAnn, .ok fastAnn =>
    match diffParsedDocs ref fastNoAnn false, diffParsedDocs ref fastAnn true with
    | none, none =>
      IO.println s!"PASS  {path}: ref={t1-t0}ms fast(noAnn)={t2-t1}ms fast(withAnn)={t3-t2}ms | decls={ref.declarations.length} axioms={ref.ontology.length} annots={ref.annotationAxioms.length} rules={ref.rules.length}"
      return true
    | some e, _ =>
      IO.println s!"FAIL  {path} (keepAnnotations=false): {e}"
      return false
    | _, some e =>
      IO.println s!"FAIL  {path} (keepAnnotations=true): {e}"
      return false
  | .error e1, .error e2, .error e3 =>
    IO.println s!"PASS  {path}: all errored (ref={e1}, noAnn={e2}, withAnn={e3})"
    return true
  | r1, r2, r3 =>
    let s1 := match r1 with | .ok _ => "ok" | .error e => s!"err({e})"
    let s2 := match r2 with | .ok _ => "ok" | .error e => s!"err({e})"
    let s3 := match r3 with | .ok _ => "ok" | .error e => s!"err({e})"
    IO.println s!"FAIL  {path}: status mismatch ref={s1} noAnn={s2} withAnn={s3}"
    return false

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.println "usage: sabrina-diff-rdfxml <file1.owl> [file2.owl ...]"
    return 2
  let mut allOk := true
  for p in args do
    let ok ← checkFile p
    if !ok then allOk := false
  return if allOk then 0 else 1
