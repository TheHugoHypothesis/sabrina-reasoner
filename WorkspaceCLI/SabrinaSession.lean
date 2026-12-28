import Sabrina.CLI.SessionMain

/-- It ends with `exit`: the end of a `main` waits for every thread, and the one that watches the memory never ends. -/
def main (args : List String) : IO Unit := do
  IO.Process.exit (← Sabrina.CLI.SessionMain.run args).toUInt8
