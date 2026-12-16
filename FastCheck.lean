/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

import Englib.Cert.Core.Linear.SparseSystemRead

/-!
# The fast command-line checker

`lake build englib-check-fast` compiles this file to a native program. It runs the same checks as
`scripts/englib-check` for the kinds that need much computing (today: `sparse-system`), many
times faster, because the checks are compiled to machine code instead of being interpreted. It
imports no Mathlib, so it builds in a minute, and is about 3 MB. It must stay a `module` with a
`public def main`, linked with `--gc-sections` (lakefile.toml): the main file of a program that is
not a module starts all of Lean, so its compiler stays in the program (124 MB).

What a passing check proves is stated and proved in Englib about the very same functions (for
`sparse-system`: `Englib.SparseSolve.solveOk_sound`); this program only runs them.

    englib-check-fast [--json] CERT.json [CERT.json ...]

Exit status: 0 if every certificate passes, 1 if one fails, 2 for a kind it does not handle (use
`scripts/englib-check` for those).
-/

open Englib.Run Englib Englib.Cert

/-- The result of one certificate: passed, the message, and the kind. -/
def checkOne (contents : String) : Bool × String × String :=
  match Json.parse contents with
  | .error e => (false, s!"not JSON: {e}", "")
  | .ok j =>
    let kind := (j.getObjValAs? String "kind").toOption.getD ""
    if kind == "sparse-system" then
      match fromJson? (α := SparseSystemLit) j >>= readSparseSystem with
      | .error e => (false, e, kind)
      | .ok I =>
        if SparseSolve.solveOk I.K I.dK I.cK I.m I.cL I.L I.f I.v I.lim then
          (true, s!"{I.K.size} unknowns, {I.nnzK} entries in K, {I.nnzL} in the factor; \
            stiffness at least {decDown (SparseSolve.stiffness I.dK I.cK I.m) 9}, \
            error at most {decUp I.bound 9} in every entry; proved by \
            Englib.SparseSolve.solveOk_sound", kind)
        else (false, sparseFailure I, kind)
    else (false, s!"kind \"{kind}\" is not handled by the fast checker; use \
      scripts/englib-check", kind)

/-- Check the files named on the command line. -/
public def main (args : List String) : IO UInt32 := do
  let json := args.contains "--json"
  let files := args.filter (· != "--json")
  if files.isEmpty then
    IO.eprintln "usage: englib-check-fast [--json] CERT.json [CERT.json ...]"
    return 2
  let mut code : UInt32 := 0
  for file in files do
    let contents ← IO.FS.readFile file
    let (ok, msg, kind) := checkOne contents
    if json then
      IO.println (Json.compress (Json.mkObj [("file", toJson file), ("ok", toJson ok),
        ("kind", toJson kind), (if ok then "verdict" else "error", toJson msg)]))
    else
      IO.println s!"{if ok then "OK  " else "FAIL"} {file}  ({msg})"
    unless ok do code := if msg.startsWith "kind \"" then max code 2 else max code 1
  return code
