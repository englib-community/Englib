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
certificate (`Englib.Cert.Arrays`) are put in place first, and the certificates that a certificate
points to are checked before it. `Englib.Cert.Check` runs it with every kind, a custom build
(`scripts/build_checker.py`) with the kinds chosen for it. The driver itself imports no Mathlib.
-/

@[expose] public section

namespace Englib.Cert.Driver

open Englib.Run Englib.Cert

/-- The names of the kinds. -/
def kindNames (kinds : List (List KindEntry)) : List String := kinds.flatten.map (·.kind)

/-- The kinds named in `names`, for a custom build (`scripts/build_checker.py`). -/
def only (names : List String) (kinds : List (List KindEntry)) : List (List KindEntry) :=
  kinds.map (·.filter fun k => names.contains k.kind)

/-- The first lines of the help text. -/
def usageHead : String :=
  "usage: englib-check [--json | --report] CERT.json [CERT.json ...]\n" ++
  "       englib-check --version\n\n" ++
  "  --json:    one JSON line per certificate\n" ++
  "  --report:  the same, plus the SHA-256 of the file, the Englib version and commit, and the\n" ++
  "             Lean function and type (its proofs) the verdict rests on\n" ++
  "  --version: the version (and, for a custom build, its certificate kinds)\n\n" ++
  "Checks Englib certificates (exact rationals):\n"

/-- The help text for the kinds given (one list per checker module). -/
def usage (kinds : List (List KindEntry)) : String :=
  usageHead ++ String.join (kinds.flatten.map (·.help)) ++
  "Exit status: 0 = all verified, 1 = some rejected, 2 = usage/IO error.\n\n" ++
  "A verified certificate means the stated model is mathematically consistent\n" ++
  "(first-order, pin-jointed, exact coordinates; exact linear model). " ++
  "It is NOT a statement that a real structure is safe. See DISCLAIMER.md."

/-- The text of `--version`: the versions of Englib and Lean; for a custom build, also that it is
one, and its kinds. -/
def versionText (kinds : List (List KindEntry)) (custom : Bool) : String :=
  s!"englib-check {englibVersion} (Lean {Lean.versionString})" ++
  if custom then
    let names := kindNames kinds
    s!"\ncustom build, {names.length} kinds: {", ".intercalate names}"
  else ""

/-- The handler of a kind, if `kinds` has it. -/
def handler? (kinds : List (List KindEntry)) (kind : String) : Option KindCheck :=
  (kinds.findSome? (·.find? (·.kind == kind))).map (·.check)

/-- The outcome reported for a certificate whose kind this custom build leaves out: nothing was
checked, so the certificate is neither accepted nor found false. -/
def notInBuildOutcome : String := "kind-not-in-build"

/-- For a custom build (`custom`): why a certificate of a kind that Englib has and `kinds` leaves
out is not checked. `none` for a kind of `kinds`, for a kind Englib does not know (a misspelt one),
and in the full build. -/
def notInBuild (kinds : List (List KindEntry)) (custom : Bool) (kind : String) : Option String :=
  if custom && (handler? kinds kind).isNone && knownFields.any (·.1 == kind) then
    some s!"not checked: this custom build of englib-check does not have the kind {kind}; the \
      full englib-check {englibVersion} has it (--version lists the kinds of this build)"
  else none

/-- The result of a certificate used as evidence, for the kinds reported by a verdict, a message
and the evidence still needed; `none` for the others. -/
def simpleResult (check : Option KindCheck) (contents : String) : Option SimpleResult :=
  match check with
  | some (.simple f) => some (f contents)
  | some (.json f) => some (Json.parse contents >>= f)
  | _ => none

/-- Check the certificate files `refs`, relative to the folder `dir`: for each, `none` if it
passes, the reason otherwise (the evidence of a `KindCheck.referring` certificate). -/
def checkReferenced (kinds : List (List KindEntry)) (custom : Bool) (dir : System.FilePath)
    (refs : List String) : IO (String → Option String) := do
  let mut results : List (String × Option String) := []
  for ref in refs do
    let why ← try
        let raw ← IO.FS.readFile (dir / ref)
        let k := (certKind raw).toOption.getD "truss-equilibrium"
        if let some e := notInBuild kinds custom k then pure (some e) else
        let refDir := ((dir / ref).parent.getD dir)
        match ← Arrays.resolve refDir raw with
        | .error e => pure (some e)
        | .ok txt =>
          pure <| match simpleResult (handler? kinds k) txt with
            | some (.ok _) => none
            | some (.error e) => some e
            | none => some s!"the kind {k} cannot be used as evidence yet: check it on its own"
      catch _ => pure (some "cannot read the file")
    results := (ref, why) :: results
  return fun ref => ((results.find? (·.1 == ref)).map (·.2)).getD (some "not checked")

/-- Check the certificate files named in `args` with the handlers of `kinds` and print one verdict
per file; `--help` or no file prints the help text. `custom` says that `kinds` is a part of
Englib's kinds: `--version` and `--report` then list them, and a certificate of another kind of
Englib is reported as not checked (`notInBuild`). Returns the exit status: `0` all verified, `1` at
least one rejected or not checked, `2` usage or I/O error. -/
def run (kinds : List (List KindEntry)) (args : List String) (custom : Bool := false) :
    IO UInt32 := do
  if args.isEmpty || args.contains "--help" || args.contains "-h" then
    IO.eprintln (usage kinds)
    return 2
  if args.contains "--version" then
    IO.println (versionText kinds custom)
    return 0
  let full := args.contains "--report"
  let json := args.contains "--json" || full
  let files := args.filter fun a => a != "--json" && a != "--report"
  let commit ← IO.getEnv "ENGLIB_COMMIT"
  if files.isEmpty then
    IO.eprintln (usage kinds)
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
      let fields := if ok || (fields.lookup "outcome").isSome then fields
        else match fields.lookup "error" with
        | some (.str e) => fields ++ [("outcome", toJson (refusalOutcome e))]
        | _ => fields
      if json then
        let summary := ((text.trimAscii.toString.dropPrefix ": ").toString.dropPrefix "(").toString
        let g := kindGuarantees.lookup kind
        let extra : List (String × Json) := if full then
            [("sha256", toJson sha), ("englib", toJson englibVersion),
              ("commit", toJson commit), ("lean", toJson Lean.versionString),
              ("verifier", toJson (g.map (·.1))), ("guarantee", toJson (g.map (·.2)))] ++
              if custom then [("customBuild", toJson (kindNames kinds))] else []
          else []
        IO.println <| Json.compress <|
          Json.mkObj ([("file", toJson path), ("ok", toJson ok), ("summary", toJson summary)] ++
            fields ++ extra)
      else
        IO.println s!"{if ok then "OK  " else "FAIL"} {path}{text}"
    if let some e := notInBuild kinds custom kind then
      report false [("kind", kind), ("error", e), ("outcome", notInBuildOutcome)] s!": {e}"
      continue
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
    let entry := handler? kinds kind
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
    match entry with
    | some (.simple f) => simple (f contents)
    | some (.json _) => pure ()
    | some (.custom f) => f kind contents report
    | some (.referring f) =>
      let (refs, check) := f contents
      check (← checkReferenced kinds custom dir refs) report
    | none =>
      report false [("kind", kind), ("error", s!"unknown certificate kind {kind}")]
        s!": unknown certificate kind {kind}"
  return if (← failed.get) then 1 else 0

end Englib.Cert.Driver
