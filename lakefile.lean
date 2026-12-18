import Lake
open System Lake DSL

package sabrinaWorkspace where
  version := v!"1.4.10"

require sabrina from "packages/sabrina"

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

@[default_target]
lean_exe "sabrina-session" where
  root := `WorkspaceCLI.SabrinaSession
  moreLinkObjs := #[leanInitShim]

lean_exe "sabrina-diff-rdfxml" where
  root := `WorkspaceCLI.DiffRDFXML
  moreLinkObjs := #[leanInitShim]

@[default_target]
lean_exe "sabrina-dev" where
  root := `WorkspaceCLI.SabrinaDev
  moreLinkObjs := #[leanInitShim]
