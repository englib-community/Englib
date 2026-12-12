import Lean

/-!
Prints, one per line, every module the command-line checker loads (`Englib.Cert.Check` and
everything it imports, Lean's own modules included). `scripts/prune_checker.py` keeps the
built files of these modules and deletes the others, to make the checker's container image
small. Run with `lake env lean --run scripts/CheckerModules.lean`.
-/

open Lean

/-- Print the modules imported, directly or not, by `Englib.Cert.Check`. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Englib.Cert.Check }] {} (loadExts := false)
  for m in env.header.moduleNames do
    IO.println m
