import Lake
open Lake DSL

package sabrinaWorkspace where
  version := v!"1.4.9"

require sabrina from "packages/sabrina"

/-- The executables import only `Lean.Data.Json` from `Lean`, but the generated `main` calls
    `lean_initialize`, which references `initialize_Lean` and so links all of `libLean`
    (leanprover/lean4#5274): ~145 MB per binary. Aliasing it to the runtime-only initializer
    links just what is used (~28 MB). Every imported module, `Lean.Data.Json` included, is
    still initialized by the module's own init chain. `--defsym` is a GNU ld / lld option, so
    the alias is applied on Linux only; macOS and Windows binaries link `libLean` in full. -/
def smallExeLinkArgs : Array String :=
  if System.Platform.isWindows || System.Platform.isOSX then #[]
  else #["-Wl,--defsym=lean_initialize=lean_initialize_runtime_module"]

@[default_target]
lean_lib Verification where
  roots := #[`Verification]

@[default_target]
lean_exe "sabrina-query" where
  root := `WorkspaceCLI.SabrinaQuery
  moreLinkArgs := smallExeLinkArgs

@[default_target]
lean_exe "sabrina-session" where
  root := `WorkspaceCLI.SabrinaSession
  moreLinkArgs := smallExeLinkArgs

lean_exe "sabrina-diff-rdfxml" where
  root := `WorkspaceCLI.DiffRDFXML
  moreLinkArgs := smallExeLinkArgs

@[default_target]
lean_exe "sabrina-dev" where
  root := `WorkspaceCLI.SabrinaDev
  moreLinkArgs := smallExeLinkArgs
