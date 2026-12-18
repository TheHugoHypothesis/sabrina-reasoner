/* Linked into every SABRINA executable (see `leanInitShim` in lakefile.lean).

   The `main` Lean generates calls `lean_initialize`, which in libLean initializes the whole
   `Lean` package and so pulls all of it into the binary (leanprover/lean4#5274). Defining
   `lean_initialize` here means the linker never fetches libLean's definition. It runs only
   the runtime initializer; every module the program imports, `Lean.Data.Json` included, is
   still initialized by its own module initializer. */
void lean_initialize_runtime_module(void);

void lean_initialize(void) {
  lean_initialize_runtime_module();
}
