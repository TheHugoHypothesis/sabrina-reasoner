import Lake
open System Lake DSL

/-! Optimized builds. `lake build -K release=true` compiles the C code with ThinLTO (Linux and
Windows) and profile-guided optimization from pgo/sabrina.profdata, and links with identical code
folding: about 12% faster than the default build. The default build skips both, since a ThinLTO
link takes about 20 s per executable. `-K pgo_generate=<libclang_rt.profile.a>` builds
instrumented executables, for scripts/pgo_profile.py, which writes the profile. Lake applies `-K`
only when it reads this file again, hence `-R`; a later `lake build` keeps the options, and
`lake build -R` returns to the default build. -/

def pgoProfile : String := (__dir__ / "pgo" / "sabrina.profdata").toString

def isRelease : Bool := get_config? release == some "true"

/-- The options the `sabrina` package gets, so that its C code is compiled the same way. -/
def sabrinaOpts : Lean.NameMap String :=
  let m : Lean.NameMap String := {}
  let m := if isRelease then (m.insert `release "true").insert `pgo_profile pgoProfile else m
  match get_config? pgo_generate with
  | some rt => m.insert `pgo_generate rt
  | none => m

def optLeancArgs : Array String :=
  if (get_config? pgo_generate).isSome then #["-fprofile-generate"]
  else if isRelease then
    (if System.Platform.isOSX then #[] else #["-flto=thin"]) ++
    #[s!"-fprofile-use={pgoProfile}", "-Wno-profile-instr-unprofiled",
      "-Wno-profile-instr-out-of-date", "-Wno-backend-plugin"]
  else #[]

/-- Link flags of the executables. The profiling runtime is linked by path: Lean's toolchain does
    not ship it, so it comes from a system clang of the same LLVM major version. -/
def optLinkArgs : Array String :=
  match get_config? pgo_generate with
  | some rt => #[rt, "-u__llvm_profile_runtime"]
  | none =>
    if isRelease && !System.Platform.isOSX then #["-flto=thin", "-O3", "-Wl,--icf=safe"] else #[]

package sabrinaWorkspace where
  version := v!"1.4.13"
  moreLeancArgs := optLeancArgs

require sabrina from "packages/sabrina" with sabrinaOpts

/-- The executables import only `Lean.Data.Json` from `Lean`, but the generated `main` calls
    `lean_initialize`, which initializes the whole `Lean` package and so links all of `libLean`
    (leanprover/lean4#5274): ~145 MB per binary. `WorkspaceCLI/lean_init_shim.c` defines
    `lean_initialize` as the runtime-only initializer, so the linker never fetches libLean's
    definition and links just what is used (~30 MB). It is a plain object file, so it works
    with every linker (GNU ld, ld64, lld in MinGW mode). -/
target leanInitShim pkg : FilePath := do
  let src ← inputTextFile <| pkg.dir / "WorkspaceCLI" / "lean_init_shim.c"
  buildLeanO (pkg.buildDir / "c" / "lean_init_shim.o") src

@[default_target]
lean_lib Verification where
  roots := #[`Verification]

@[default_target]
lean_exe "sabrina-query" where
  root := `WorkspaceCLI.SabrinaQuery
  moreLinkObjs := #[leanInitShim]
  moreLinkArgs := optLinkArgs

@[default_target]
lean_exe "sabrina-session" where
  root := `WorkspaceCLI.SabrinaSession
  moreLinkObjs := #[leanInitShim]
  moreLinkArgs := optLinkArgs

lean_exe "sabrina-diff-rdfxml" where
  root := `WorkspaceCLI.DiffRDFXML
  moreLinkObjs := #[leanInitShim]
  moreLinkArgs := optLinkArgs

@[default_target]
lean_exe "sabrina-dev" where
  root := `WorkspaceCLI.SabrinaDev
  moreLinkObjs := #[leanInitShim]
  moreLinkArgs := optLinkArgs
