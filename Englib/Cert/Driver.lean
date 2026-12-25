/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Cert.Fields
public import Englib.Cert.Sha256
public import Englib.Cert.Arrays

/-!
# The command-line checker's driver

What `englib-check` does with its arguments, for a given list of certificate kinds: read each
file, refuse a top-level field its kind does not know, check it with its kind's handler and
print one verdict per file (one JSON line with `--json`; with `--report`, also the SHA-256 of the
file, the versions and the function and type the verdict rests on). Arrays in files beside a
certificate (`Englib.Cert.Arrays`) are put in place first. `Englib.Cert.Check` runs it
with every kind. The driver itself imports no Mathlib.
-/

@[expose] public section

namespace Englib.Cert.Driver

open Englib.Run Englib.Cert

/-- A handler for a kind that is not in the list given to `run` (`requirements`, which checks
the certificates it points to, and `truss-equilibrium`): the file's path and contents, and how
to report. -/
abbrev Special := String → String → Report → IO Unit

/-- Check the certificate files named in `args` with the handlers of `kinds` (then `special`) and
print one verdict per file. `usage` is printed for `--help` or no file. Returns the exit status:
`0` all verified, `1` at least one rejected, `2` usage or I/O error. -/
def run (kinds : List KindEntry) (special : String → Option Special) (usage : String)
    (args : List String) : IO UInt32 := do
  if args.isEmpty || args.contains "--help" || args.contains "-h" then
    IO.eprintln usage
    return 2
  let full := args.contains "--report"
  let json := args.contains "--json" || full
  let files := args.filter fun a => a != "--json" && a != "--report"
  let commit ← IO.getEnv "ENGLIB_COMMIT"
  if files.isEmpty then
    IO.eprintln usage
    return 2
  let failed ← IO.mkRef false
  for path in files do
    let raw ← try IO.FS.readFile path catch e => do
      IO.eprintln s!"englib-check: cannot read {path}: {e}"
      return 2
    let dir := (System.FilePath.mk path).parent.getD "."
    -- one quick look at the top level (no JSON tree) gives the kind and the field names
    let top := scanTop raw
    let kind := match top with
      | some (k, _) => k.getD "truss-equilibrium"
      | none => (certKind raw).toOption.getD "truss-equilibrium"
    -- the hash is taken now, so that `report` does not keep the text alive while it is checked
    let sha := if full then Sha256.hex raw.toUTF8 else ""
    let report : Report := fun ok fields text => do
      unless ok do failed.set true
      -- a refusal says whether it is "not proved with the data given" or another refusal
      let fields := if ok then fields else match fields.lookup "error" with
        | some (.str e) => fields ++ [("outcome", toJson (refusalOutcome e))]
        | _ => fields
      if json then
        let summary := ((text.trimAscii.toString.dropPrefix ": ").toString.dropPrefix "(").toString
        let g := kindGuarantees.lookup kind
        let extra : List (String × Json) := if full then
            [("sha256", toJson sha), ("englib", toJson englibVersion),
              ("commit", toJson commit), ("lean", toJson Lean.versionString),
              ("verifier", toJson (g.map (·.1))), ("guarantee", toJson (g.map (·.2)))]
          else []
        IO.println <| Json.compress <|
          Json.mkObj ([("file", toJson path), ("ok", toJson ok), ("summary", toJson summary)] ++
            fields ++ extra)
      else
        IO.println s!"{if ok then "OK  " else "FAIL"} {path}{text}"
    -- a reference to a file does not change the names of the top-level fields
    if let some f := unknownField kind raw top then
      let e := s!"unknown field \"{f}\" for kind {kind} (check its spelling; the accepted \
        fields are in schemas/)"
      report false [("kind", kind), ("error", e)] s!": {e}"
      continue
    let simple (r : SimpleResult) : IO Unit :=
      match r with
      | .ok (verdict, msg, evidence) =>
        report true [("kind", kind), ("verdict", verdict),
          ("evidenceNeeded", toJson evidence)]
          (msg ++ s!"evidence still needed: {evidence})")
      | .error e =>
        report false [("kind", kind), ("error", e)] s!": {e}"
    let entry := (kinds.find? (·.kind == kind)).map (·.check)
    -- a kind that reads the JSON value gets the arrays from files in binary form
    if let some (KindCheck.json f) := entry then
      match ← Arrays.resolveJson dir raw with
      | .ok j => simple (f j)
      | .error e => report false [("kind", kind), ("error", e)] s!": {e}"
      continue
    let contents ← match ← Arrays.resolve dir raw with
      | .ok c => pure c
      | .error e =>
        report false [("kind", kind), ("error", e)] s!": {e}"
        continue
    match entry, special kind with
    | some (KindCheck.simple f), _ => simple (f contents)
    | some (KindCheck.json _), _ => pure ()
    | some (KindCheck.custom f), _ => f kind contents report
    | none, some g => g path contents report
    | none, none =>
      report false [("kind", kind), ("error", s!"unknown certificate kind {kind}")]
        s!": unknown certificate kind {kind}"
  return if (← failed.get) then 1 else 0

end Englib.Cert.Driver
