/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Optimization.Vipr.Defs

/-!
# Certificates: proofs of mixed-integer linear programs (`vipr`)

Reads a proof in the VIPR format (versions 1.0 and 1.1), as written by exact mixed-integer
solvers, and checks it with exact fractions (`Englib.Core.Optimization.Vipr`). A verified
certificate comes with a **proof** that no point is feasible, or that the optimum lies within the
claimed bounds. The two incomplete forms of version 1.1 (`lin weak`, `lin incomplete`) are
refused: complete them first.

## Main definitions

* `Cert.ViprLit`: the raw, untrusted schema.
* `Cert.VerifiedVipr`: the parsed program and proof with a **proof** that the check passes.
* `Cert.verifyVipr`, `Cert.verifyViprJson`.

## Main statements

* `Cert.VerifiedVipr.sound` (in `Vipr/Meaning`).

## Tags

certificate, mixed-integer programming, VIPR, optimality, infeasibility, branch and bound
-/

@[expose] public section

open Englib.Run Englib.Vipr

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ViprLit where
  /-- Must be `"vipr"`. -/
  kind : String
  /-- The text of the VIPR file. -/
  proof : String
  deriving FromJson, ToJson

/-- Reading the words of a VIPR file one after the other. -/
abbrev ViprRead := StateT (List String) (Except String)

/-- The words of a file, without comment lines. -/
def viprWords (text : String) : List String :=
  (text.splitOn "\n").filterMap (fun line =>
    if line.startsWith "%" then none
    else some (((line.map fun c => if c == '\t' || c == '\r' then ' ' else c).splitOn " ").filter
      (· ≠ ""))) |>.flatten

/-- The next word. -/
def viprWord : ViprRead String := fun words =>
  match words with
  | [] => .error "the proof ends too early"
  | w :: rest => .ok (w, rest)

/-- The next word, which must be `expected`. -/
def viprExpect (expected : String) : ViprRead Unit := do
  let w ← viprWord
  unless w = expected do throw s!"expected \"{expected}\", got \"{w}\""

/-- The next word as a natural number. -/
def viprNat : ViprRead Nat := do
  let w ← viprWord
  match w.toNat? with
  | some n => pure n
  | none => throw s!"expected a natural number, got \"{w}\""

/-- A number: a whole number, a fraction `a/b` or a finite decimal. -/
def viprNumber (w : String) : Option Rat :=
  let (sign, body) : Int × String :=
    if w.startsWith "-" then (-1, (w.drop 1).toString)
    else if w.startsWith "+" then (1, (w.drop 1).toString)
    else (1, w)
  match body.splitOn "/" with
  | [a, b] =>
    match a.toNat?, b.toNat? with
    | some a, some b => if b = 0 then none else some (mkRat (sign * a) b)
    | _, _ => none
  | [_] =>
    match body.splitOn "." with
    | [a] => a.toNat?.map fun a => mkRat (sign * a) 1
    | [a, b] =>
      match a.toNat?, b.toNat? with
      | some a', some b' => some (mkRat (sign * (a' * 10 ^ b.length + b')) (10 ^ b.length))
      | _, _ => none
    | _ => none
  | _ => none

/-- The next word as a number. -/
def viprRat : ViprRead Rat := do
  let w ← viprWord
  match viprNumber w with
  | some q => pure q
  | none => throw s!"expected a number, got \"{w}\""

/-- `k` times the same, in order. -/
def viprMany {α : Type} (p : ViprRead α) : Nat → List α → ViprRead (List α)
  | 0, acc => pure acc.reverse
  | k + 1, acc => do
    let a ← p
    viprMany p k (a :: acc)

/-- `k` pairs of an index below `bound` and a number. -/
def viprPairs (what : String) (bound k : Nat) : ViprRead (List (Nat × Rat)) :=
  viprMany (do
    let i ← viprNat
    unless i < bound do throw s!"{what} {i} does not exist"
    let v ← viprRat
    pure (i, v)) k []

/-- A constraint: name, sense, right-hand side and coefficients (or `OBJ`). -/
def viprRow (n : Nat) (obj : Terms) : ViprRead Row := do
  let _ ← viprWord
  let sense : Int ← match ← viprWord with
    | "L" => pure (-1)
    | "E" => pure 0
    | "G" => pure 1
    | s => throw s!"the sense must be L, E or G, got \"{s}\""
  let rhs ← viprRat
  let w ← viprWord
  let terms ← if w = "OBJ" then pure obj else
    match w.toNat? with
    | some k => do pure (norm (← viprPairs "variable" n k))
    | none => throw s!"expected the number of coefficients, got \"{w}\""
  pure { terms, sense, rhs }

/-- The reason of a derived constraint, in braces. -/
def viprReason (index : Nat) : ViprRead Reason := do
  viprExpect "{"
  let kind ← viprWord
  let parts : ViprRead (List (Nat × Rat)) := do
    let w ← viprWord
    match w.toNat? with
    | some k => viprPairs "constraint" index k
    | none =>
      if w = "weak" || w = "incomplete" then
        throw s!"\"lin {w}\" is an incomplete proof step: complete the proof first (viprcomp)"
      else throw s!"expected the number of constraints, got \"{w}\""
  let reason ← match kind with
    | "asm" => pure Reason.asm
    | "sol" => pure Reason.sol
    | "lin" => do pure (Reason.lin (← parts))
    | "rnd" => do pure (Reason.rnd (← parts))
    | "uns" => do
      pure (Reason.uns (← viprNat) (← viprNat) (← viprNat) (← viprNat))
    | s => throw s!"unknown reason \"{s}\""
  viprExpect "}"
  pure reason

/-- A read proof. -/
structure ViprProof where
  /-- The program. -/
  problem : Problem
  /-- The number of variables. -/
  vars : Nat
  /-- What is claimed. -/
  claim : Claim
  /-- The given solutions. -/
  sols : List (Array Rat)
  /-- The derivations. -/
  derivs : List Deriv

/-- A bound of the claim: a number, or the word for no bound. -/
def viprBound (none_ : String) : ViprRead (Option Rat) := do
  let w ← viprWord
  if w = none_ then pure none else
    match viprNumber w with
    | some q => pure (some q)
    | none => throw s!"expected a bound or {none_}, got \"{w}\""

/-- Read a whole file. -/
def viprRead : ViprRead ViprProof := do
  viprExpect "VER"
  let version ← viprWord
  unless version = "1.0" || version = "1.1" do throw s!"unknown version {version}"
  viprExpect "VAR"
  let n ← viprNat
  let _ ← viprMany viprWord n []
  viprExpect "INT"
  let k ← viprNat
  let ints ← viprMany (do
    let i ← viprNat
    unless i < n do throw s!"INT: variable {i} does not exist"
    pure i) k []
  let isInt := ints.foldl (fun a i => a.set! i true) (Array.replicate n false)
  viprExpect "OBJ"
  let isMin ← match ← viprWord with
    | "min" => pure true
    | "max" => pure false
    | s => throw s!"OBJ: expected min or max, got \"{s}\""
  let obj := norm (← viprPairs "variable" n (← viprNat))
  viprExpect "CON"
  let m ← viprNat
  let _ ← viprNat
  let cons ← viprMany (viprRow n obj) m []
  viprExpect "RTP"
  let claim ← match ← viprWord with
    | "infeas" => pure Claim.infeasible
    | "range" => do
      let lower ← viprBound "-inf"
      let upper ← viprBound "inf"
      if lower.isNone && upper.isNone then throw "RTP: nothing is claimed"
      pure (Claim.range lower upper)
    | s => throw s!"RTP: expected infeas or range, got \"{s}\""
  viprExpect "SOL"
  let s ← viprNat
  let sols ← viprMany (do
    let _ ← viprWord
    let pairs ← viprPairs "variable" n (← viprNat)
    pure (pairs.foldl (fun a p => a.modify p.1 (· + p.2)) (Array.replicate n 0))) s []
  viprExpect "DER"
  let d ← viprNat
  let mut derivs : Array Deriv := #[]
  for j in [0:d] do
    let row ← viprRow n obj
    let reason ← viprReason (m + j)
    let _ ← viprWord
    derivs := derivs.push { row, reason }
  unless (← get).isEmpty do throw "there is text after the last derivation"
  pure { problem := { isInt := fun i => isInt.getD i false, isMin, obj, cons }, vars := n, claim,
         sols, derivs := derivs.toList }

/-- A verified proof. -/
structure VerifiedVipr where
  /-- The proof as read. -/
  data : ViprProof
  /-- **Proof** that the check passes. -/
  valid : data.problem.check data.claim data.sols data.derivs = .ok ()

/-- Validate a raw certificate, naming the first step that fails. -/
def verifyVipr (c : ViprLit) : Except String VerifiedVipr := do
  unless c.kind = "vipr" do throw s!"kind: expected \"vipr\", got \"{c.kind}\""
  let (data, _) ← viprRead (viprWords c.proof)
  match h : data.problem.check data.claim data.sols data.derivs with
  | .ok () => pure ⟨data, h⟩
  | .error e => throw e

/-- Parse a JSON string and `verifyVipr` it. -/
def verifyViprJson (s : String) : Except String VerifiedVipr := do
  let j ← Json.parse s
  let c ← fromJson? (α := ViprLit) j
  verifyVipr c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CoreOptimizationVipr

open Englib.Run Englib.Cert Englib.Vipr

/-- Checks `vipr` certificates. -/
def checkVipr : KindCheck := .custom fun kind contents report => do
  match verifyViprJson contents with
  | .ok W =>
    let d := W.data
    let sizes := s!"{d.vars} variables, {d.problem.cons.length} constraints, " ++
      s!"{d.derivs.length} derived"
    match d.claim with
    | .infeasible =>
      report true [("kind", kind), ("verdict", "infeasible"), ("variables", d.vars),
        ("derivations", d.derivs.length)] s!"  (infeasible: {sizes})"
    | .range lower upper =>
      let show_ (b : Option Rat) (other : String) := (b.map toString).getD other
      report true [("kind", kind), ("verdict", "optimum-bounded"), ("variables", d.vars),
        ("derivations", d.derivs.length), ("lower", show_ lower "-inf"),
        ("upper", show_ upper "inf")]
        (s!"  (optimum-bounded: {show_ lower "-inf"} ≤ optimum ≤ {show_ upper "inf"}; " ++
          s!"{sizes})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "vipr", check := checkVipr,
    help :=
      "  kind = vipr: a proof of a mixed-integer linear program (VIPR format): infeasible,\n" ++
      "                          or the optimum is within bounds\n" }]

end Englib.Cert.Kinds.CoreOptimizationVipr
