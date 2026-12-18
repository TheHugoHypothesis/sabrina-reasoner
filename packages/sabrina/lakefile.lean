import Lake
open Lake DSL

package sabrina where
  version := v!"1.4.10"

@[default_target]
lean_lib Sabrina where
  globs := #[Glob.one `Sabrina, Glob.submodules `Sabrina]

lean_lib SabrinaTests where
  srcDir := "tests"
  globs := #[Glob.one `SabrinaTests, Glob.submodules `SabrinaTests]

/-- Worked examples and test instances of the decision procedures: proofs and `#guard` checks
    about concrete ontologies. Not imported by `Sabrina`; built through `Verification`. -/
lean_lib SabrinaExamples where
  srcDir := "examples"
  globs := #[Glob.submodules `SabrinaExamples]
