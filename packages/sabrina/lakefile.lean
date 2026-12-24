import Lake
open Lake DSL

/-- C compiler flags for optimized builds; the workspace lakefile sets the options (`-K release=true`
    there). `release`: ThinLTO (not on macOS, whose linker does not take LTO objects from Lean's
    clang) and profile-guided optimization from `pgo_profile`. `pgo_generate`: an instrumented
    build, for scripts/pgo_profile.py. -/
def optLeancArgs : Array String :=
  if (get_config? pgo_generate).isSome then #["-fprofile-generate"]
  else if get_config? release == some "true" then
    (if System.Platform.isOSX then #[] else #["-flto=thin"]) ++
    match get_config? pgo_profile with
    | some p => #[s!"-fprofile-use={p}", "-Wno-profile-instr-unprofiled",
        "-Wno-profile-instr-out-of-date", "-Wno-backend-plugin"]
    | none => #[]
  else #[]

package sabrina where
  version := v!"1.4.13"
  moreLeancArgs := optLeancArgs

@[default_target]
lean_lib Sabrina where
  globs := #[Glob.one `Sabrina, Glob.submodules `Sabrina]

/-- The proofs about the code in `Sabrina`, in the same folders (`Proofs/Kernel/SatCheck.lean` is
    about `Sabrina/Kernel/SatCheck.lean`). A theorem stays in `Sabrina` only when code uses it. -/
@[default_target]
lean_lib Proofs where
  globs := #[Glob.one `Proofs, Glob.submodules `Proofs]

lean_lib SabrinaTests where
  srcDir := "tests"
  globs := #[Glob.one `SabrinaTests, Glob.submodules `SabrinaTests]

/-- Worked examples and test instances of the decision procedures: proofs and `#guard` checks
    about concrete ontologies. Not imported by `Sabrina`; built through `Verification`. -/
lean_lib SabrinaExamples where
  srcDir := "examples"
  globs := #[Glob.submodules `SabrinaExamples]
