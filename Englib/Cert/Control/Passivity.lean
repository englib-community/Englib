/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Control.Passivity.Continuous.Defs

/-!
# Passivity certificates (JSON)

A `dlti-passivity` certificate claims that `x[k+1] = A x[k] + B w[k]`,
`z[k] = C x[k] + D w[k]` (as many outputs as inputs) is passive with input excess `ν` and
output excess `ρ`, with the witness of `Englib.Control.Passivity`; a `ctlti-passivity`
certificate claims the same for `ẋ = A x + B w`, `z = C x + D w`
(`Englib.Control.Passivity.Continuous`):

```json
{ "kind": "dlti-passivity",
  "A": [[...]], "B": [[...]], "C": [[...]], "D": [[...]],
  "P": [[...]], "nu": {...}, "rho": {...},
  "L0": [[...]], "D0": [...], "LM": [[...]], "DM": [...] }
```

with `P = L0·diag(D0)·L0ᵀ`, `D0 ≥ 0`, `M = LM·diag(DM)·LMᵀ`, `DM ≥ 0`, where `M` is the
passivity matrix (`StateSpace.pasMatrix` or `StateSpace.ctPasMatrix`, states first, then
inputs).

## Main definitions

* `Cert.PassivityLit`: the raw, untrusted schema.
* `Cert.VerifiedPassivity`, `Cert.verifyPassivity`, `Cert.verifyPassivityJson` (discrete).
* `Cert.VerifiedCTPassivity`, `Cert.verifyCTPassivity`, `Cert.verifyCTPassivityJson`
  (continuous).

## Main statements

In `Englib.Cert.Control.Passivity.Meaning`, with Mathlib:

* `Cert.VerifiedPassivity.passive`: from rest,
  `ν Σ |w[k]|² + ρ Σ |z[k]|² ≤ 2 Σ w[k] · z[k]`.
* `Cert.VerifiedCTPassivity.passive`: over `ℝ`, from rest and for a continuous input,
  `ν ∫₀ᵀ |w|² + ρ ∫₀ᵀ |z|² ≤ 2 ∫₀ᵀ w · z`.

## Tags

certificate, passivity, positive-real lemma, supply rate, JSON
-/

@[expose] public section

open Englib.Run Englib.MatQ

namespace Englib.Cert

/-- Raw (untrusted) passivity certificate. -/
structure PassivityLit where
  /-- `"dlti-passivity"` or `"ctlti-passivity"`. -/
  kind : String
  /-- State matrix, `n × n`. -/
  A : Array (Array RatLit)
  /-- Input matrix, `n × m`. -/
  B : Array (Array RatLit)
  /-- Output matrix, `m × n` (one output per input). -/
  C : Array (Array RatLit)
  /-- Feedthrough matrix, `m × m`. -/
  D : Array (Array RatLit)
  /-- Storage matrix, `n × n`. -/
  P : Array (Array RatLit)
  /-- The input excess `ν` (`0` for plain passivity). -/
  nu : RatLit
  /-- The output excess `ρ` (`0` for plain passivity). -/
  rho : RatLit
  /-- Factor of `P`. -/
  L0 : Array (Array RatLit)
  /-- Diagonal of the factorisation of `P`. -/
  D0 : Array RatLit
  /-- Factor of the passivity matrix, `(n + m) × (n + m)`. -/
  LM : Array (Array RatLit)
  /-- Diagonal of the factorisation of the passivity matrix. -/
  DM : Array RatLit
  deriving FromJson, ToJson, Repr

/-- A verified discrete-time passivity certificate. -/
structure VerifiedPassivity where
  /-- Number of states. -/
  n : Nat
  /-- Number of inputs (and of outputs). -/
  m : Nat
  /-- The system. -/
  G : DLTIQ n m m
  /-- The witness. -/
  cert : PassivityCertQ n m
  /-- **Proof** of validity. -/
  valid : cert.Valid G

/-- A verified continuous-time passivity certificate. -/
structure VerifiedCTPassivity where
  /-- Number of states. -/
  n : Nat
  /-- Number of inputs (and of outputs). -/
  m : Nat
  /-- The system. -/
  G : DLTIQ n m m
  /-- The witness. -/
  cert : PassivityCertQ n m
  /-- **Proof** of validity. -/
  valid : cert.ValidCT G

section Parse

/-- The parts shared by both kinds: shapes, the system, `P`, its factorisation, and the
factor and diagonal of the passivity matrix (states first, then inputs). -/
def passivityParts (c : PassivityLit) : Except String (Σ n m : Nat,
    DLTIQ n m m × (Fin n → Fin n → Rat) ×
    (Fin n → Fin n → Rat) × (Fin n → Rat) × (Fin n ⊕ Fin m → Fin n ⊕ Fin m → Rat) ×
    (Fin n ⊕ Fin m → Rat)) := do
  let n := c.A.size
  needSome "A" "state" n
  let m := (c.B.getD 0 #[]).size
  unless c.C.size = m do
    throw s!"C has {c.C.size} rows but B has {m} columns: passivity pairs each input with one \
      output (w · z is a power), so there must be as many outputs as inputs"
  checkMatrix "A" c.A n n
  checkMatrix "B" c.B n m
  checkMatrix "C" c.C m n
  checkMatrix "D" c.D m m
  checkMatrix "P" c.P n n
  checkMatrix "L0" c.L0 n n
  checkVector "D0" c.D0 n
  checkMatrix "LM" c.LM (n + m) (n + m)
  checkVector "DM" c.DM (n + m)
  if c.nu.den = 0 then throw "nu: zero denominator"
  if c.rho.den = 0 then throw "rho: zero denominator"
  let mat {r s : Nat} (a : Array (Array RatLit)) : (Fin r → Fin s → Rat) :=
    fun i j => entry a i j
  let idx : Fin n ⊕ Fin m → Nat := Sum.elim (·.val) (n + ·.val)
  let D0 : Fin n → Rat := fun i => vecEntry c.D0 i
  if let some i := (List.finRange n).find? (fun i => decide (D0 i < 0)) then
    throw s!"D0[{i}] is negative"
  if let some i := (List.range (n + m)).find? (fun i => decide ((vecEntry c.DM i) < 0)) then
    throw s!"DM[{i}] is negative"
  let P : (Fin n → Fin n → Rat) := mat c.P
  let L0 : (Fin n → Fin n → Rat) := mat c.L0
  unless decide (Same P (ldl L0 D0)) do
    throw "P ≠ L0·diag(D0)·L0ᵀ"
  pure ⟨n, m, ⟨mat c.A, mat c.B, mat c.C, mat c.D⟩, P, L0, D0,
    fun i j => entry c.LM (idx i) (idx j), fun i => vecEntry c.DM (idx i)⟩

/-- A precise reason when the passivity matrix `M` has a negative diagonal entry (then no
factorisation with a nonnegative diagonal exists); `none` otherwise. -/
def passivityDiagnostic {n m : Nat} (M : (Fin n ⊕ Fin m → Fin n ⊕ Fin m → Rat)) :
    Option String :=
  match (List.finRange m).find? (fun j => decide (M (.inr j) (.inr j) < 0)) with
  | some j => some s!"the passivity matrix has M[input {j}, input {j}] = \
      {M (.inr j) (.inr j)} < 0: with this P, nu and rho, a pulse on input {j} takes out \
      more energy than it puts in (the system is not passive with these excesses; try \
      smaller nu or rho)"
  | none =>
    match (List.finRange n).find? (fun i => decide (M (.inl i) (.inl i) < 0)) with
    | some i => some s!"the passivity matrix has M[state {i}, state {i}] = \
        {M (.inl i) (.inl i)} < 0: along state {i} the system does not dissipate enough \
        for this P and rho (P is not a storage function with these excesses; try a smaller \
        rho)"
    | none => none

/-- Validate a raw discrete-time passivity certificate. -/
def verifyPassivity (c : PassivityLit) : Except String VerifiedPassivity := do
  unless c.kind = "dlti-passivity" do
    throw s!"kind: expected \"dlti-passivity\", got \"{c.kind}\""
  let ⟨n, m, G, P, L0, D0, LM, DM⟩ ← passivityParts c
  let cert : PassivityCertQ n m := ⟨P, c.nu.toRat, c.rho.toRat, L0, D0, LM, DM⟩
  let M := PassivityCertQ.pasMatrix G P cert.nu cert.rho
  if let some e := passivityDiagnostic M then throw e
  unless decide (Same M (ldl LM DM)) do
    throw "the passivity matrix of P, nu and rho ≠ LM·diag(DM)·LMᵀ (P does not prove \
      passivity with these excesses for this system)"
  if h : cert.Valid G then pure ⟨n, m, G, cert, h⟩
  else throw "certificate invalid"

/-- Validate a raw continuous-time passivity certificate. -/
def verifyCTPassivity (c : PassivityLit) : Except String VerifiedCTPassivity := do
  unless c.kind = "ctlti-passivity" do
    throw s!"kind: expected \"ctlti-passivity\", got \"{c.kind}\""
  let ⟨n, m, G, P, L0, D0, LM, DM⟩ ← passivityParts c
  let cert : PassivityCertQ n m := ⟨P, c.nu.toRat, c.rho.toRat, L0, D0, LM, DM⟩
  let M := PassivityCertQ.ctPasMatrix G P cert.nu cert.rho
  if let some e := passivityDiagnostic M then throw e
  unless decide (Same M (ldl LM DM)) do
    throw "the passivity matrix of P, nu and rho ≠ LM·diag(DM)·LMᵀ (P does not prove \
      passivity with these excesses for this system)"
  if h : cert.ValidCT G then pure ⟨n, m, G, cert, h⟩
  else throw "certificate invalid"

/-- Parse a JSON string and `verifyPassivity` it. -/
def verifyPassivityJson (s : String) : Except String VerifiedPassivity := do
  verifyPassivity (← fromJson? (α := PassivityLit) (← Json.parse s))

/-- Parse a JSON string and `verifyCTPassivity` it. -/
def verifyCTPassivityJson (s : String) : Except String VerifiedCTPassivity := do
  verifyCTPassivity (← fromJson? (α := PassivityLit) (← Json.parse s))

end Parse

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ControlPassivity

open Englib.Run Englib.Cert

/-- Checks `dlti-passivity` and `ctlti-passivity` certificates. -/
def checkDltiPassivity : KindCheck := .custom fun kind contents report => do
  let res : Except String (Rat × Rat × Nat × Nat) :=
    if kind == "dlti-passivity" then
      (verifyPassivityJson contents).map fun V => (V.cert.nu, V.cert.rho, V.n, V.m)
    else (verifyCTPassivityJson contents).map fun V => (V.cert.nu, V.cert.rho, V.n, V.m)
  match res with
  | .ok (nu, rho, n, m) =>
    let (s, ww, zz) := if kind == "dlti-passivity" then
        ("sum over k of", "sum |w_k|^2", "sum |z_k|^2")
      else ("integral of", "integral of |w|^2", "integral of |z|^2")
    let verdict := if nu = 0 ∧ rho = 0 then "passive"
      else if 0 ≤ nu ∧ 0 ≤ rho then "strictly-passive" else "passive-with-shortage"
    report true [("kind", kind), ("verdict", verdict), ("states", n), ("ports", m),
      ("nu", toString nu), ("rho", toString rho)]
      (s!"  ({verdict}: from rest, nu {ww} + rho {zz} ≤ 2 {s} w . z for every input, " ++
        s!"nu = {nu}, rho = {rho}" ++
        (if 0 ≤ nu ∧ 0 ≤ rho then "; the system never gives back more energy than it " ++
          "received" else "") ++ s!"; states = {n}, ports = {m})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "dlti-passivity", check := checkDltiPassivity,
    help :=
      "  kind = dlti-passivity / ctlti-passivity: the system cannot create energy (from rest,\n" ++
      "                          the energy put in, sum or integral of w . z, is never" ++
      " negative)\n" },
  { kind := "ctlti-passivity", check := checkDltiPassivity }]

end Englib.Cert.Kinds.ControlPassivity
