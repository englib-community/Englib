/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Control.LQR.Defs

/-!
# Optimal-control certificates (JSON)

A `dlti-lqr` certificate claims that the state feedback `u = F x` on
`x[k+1] = A x[k] + B u[k]` costs at most `x₀ᵀ P x₀` for the cost
`Σ (xᵀ Q x + uᵀ R u)`, that no input sequence costs less than `x₀ᵀ Pl x₀` (with its end
state), and that `F` is within the factor `1 + gap` of the best (`Englib.Control.LQR`):

```json
{ "kind": "dlti-lqr",
  "A": [[...]], "B": [[...]], "Q": [[...]], "R": [[...]],
  "F": [[...]], "P": [[...]], "Pl": [[...]], "gap": {...},
  "L0": [[...]], "D0": [...], "LU": [[...]], "DU": [...],
  "LL": [[...]], "DL": [...], "LG": [[...]], "DG": [...] }
```

with `P = L0·diag(D0)·L0ᵀ`, `P − (A+BF)ᵀP(A+BF) − Q − FᵀRF = LU·diag(DU)·LUᵀ`,
`[[Q + AᵀPlA − Pl, AᵀPlB], [BᵀPlA, R + BᵀPlB]] = LL·diag(DL)·LLᵀ` (states first, then inputs,
`(n + m) × (n + m)`), `(1 + gap)·Pl − P = LG·diag(DG)·LGᵀ`, every diagonal `≥ 0` and
`gap ≥ 0`.

## Main definitions

* `Cert.LQRLit`: the raw, untrusted schema.
* `Cert.VerifiedLQR`, `Cert.verifyLQR`, `Cert.verifyLQRJson`.

## Main statements

In `Englib.Cert.Control.LQR.Meaning`, with Mathlib:

* `Cert.VerifiedLQR.cost_le`: the cost of `F` from `x₀` is at most `x₀ᵀ P x₀`.
* `Cert.VerifiedLQR.cost_le_gap_of_rest`: at most `1 + gap` times the cost of any input
  sequence that brings the state to rest.

## Tags

certificate, LQR, optimal control, optimality gap, JSON
-/

@[expose] public section

open Englib.Run Englib.MatQ

namespace Englib.Cert

/-- Raw (untrusted) optimal-control certificate. -/
structure LQRLit where
  /-- `"dlti-lqr"`. -/
  kind : String
  /-- State matrix, `n × n`. -/
  A : Array (Array RatLit)
  /-- Input matrix, `n × m`. -/
  B : Array (Array RatLit)
  /-- State weight, `n × n`. -/
  Q : Array (Array RatLit)
  /-- Command weight, `m × m`. -/
  R : Array (Array RatLit)
  /-- The gain, `m × n`: the command is `u = F x`. -/
  F : Array (Array RatLit)
  /-- Upper-bound matrix, `n × n`. -/
  P : Array (Array RatLit)
  /-- Lower-bound matrix, `n × n`. -/
  Pl : Array (Array RatLit)
  /-- The claimed gap: the cost of `F` is at most `1 + gap` times the best. -/
  gap : RatLit
  /-- Factor of `P`. -/
  L0 : Array (Array RatLit)
  /-- Diagonal for `P`. -/
  D0 : Array RatLit
  /-- Factor of the upper-bound matrix, `n × n`. -/
  LU : Array (Array RatLit)
  /-- Diagonal for the upper-bound matrix. -/
  DU : Array RatLit
  /-- Factor of the lower-bound matrix, `(n + m) × (n + m)`, states first. -/
  LL : Array (Array RatLit)
  /-- Diagonal for the lower-bound matrix. -/
  DL : Array RatLit
  /-- Factor of `(1 + gap)·Pl − P`, `n × n`. -/
  LG : Array (Array RatLit)
  /-- Diagonal for `(1 + gap)·Pl − P`. -/
  DG : Array RatLit
  deriving FromJson, ToJson, Repr

/-- A verified optimal-control certificate. -/
structure VerifiedLQR where
  /-- Number of states. -/
  n : Nat
  /-- Number of commands. -/
  m : Nat
  /-- The model (no outputs). -/
  G : DLTIQ n m 0
  /-- State weight. -/
  Q : Fin n → Fin n → Rat
  /-- Command weight. -/
  R : Fin m → Fin m → Rat
  /-- The witness. -/
  cert : LQRCertQ n m
  /-- **Proof** of validity. -/
  valid : cert.Valid G Q R

section Parse

/-- The index of `Fin n ⊕ Fin m` in a list of `n + m` rows: states first, then inputs. -/
def sumIndex {n m : Nat} (i : Fin n ⊕ Fin m) : Nat := Sum.elim (·.val) (n + ·.val) i

/-- The first negative entry of a diagonal, as a refusal. -/
def checkDiag (name what : String) (d : List Rat) : Except String Unit :=
  match (List.range d.length).find? (fun i => decide (d.getD i 0 < 0)) with
  | some i => throw s!"{what} is not proved: {name}[{i}] = {exactText (d.getD i 0)} is \
      negative"
  | none => pure ()

/-- Validate a raw optimal-control certificate. -/
def verifyLQR (c : LQRLit) : Except String VerifiedLQR := do
  unless c.kind = "dlti-lqr" do
    throw s!"kind: expected \"dlti-lqr\", got \"{c.kind}\""
  let n := c.A.size
  needSome "A" "state" n
  let m := (c.B.getD 0 #[]).size
  checkMatrix "A" c.A n n
  checkMatrix "B" c.B n m
  checkMatrix "Q" c.Q n n
  checkMatrix "R" c.R m m
  checkMatrix "F" c.F m n
  checkMatrix "P" c.P n n
  checkMatrix "Pl" c.Pl n n
  checkMatrix "L0" c.L0 n n
  checkVector "D0" c.D0 n
  checkMatrix "LU" c.LU n n
  checkVector "DU" c.DU n
  checkMatrix "LL" c.LL (n + m) (n + m)
  checkVector "DL" c.DL (n + m)
  checkMatrix "LG" c.LG n n
  checkVector "DG" c.DG n
  if c.gap.den = 0 then throw "gap: zero denominator"
  let mat {r s : Nat} (a : Array (Array RatLit)) : Fin r → Fin s → Rat :=
    fun i j => entry a i j
  let vec (a : Array RatLit) : Fin n → Rat := fun i => vecEntry a i
  let G : DLTIQ n m 0 := ⟨mat c.A, mat c.B, fun i => i.elim0, fun i => i.elim0⟩
  let Q : Fin n → Fin n → Rat := mat c.Q
  let R : Fin m → Fin m → Rat := mat c.R
  let LL : Fin n ⊕ Fin m → Fin n ⊕ Fin m → Rat :=
    fun i j => entry c.LL (sumIndex i) (sumIndex j)
  let DL : Fin n ⊕ Fin m → Rat := fun i => vecEntry c.DL (sumIndex i)
  let cert : LQRCertQ n m :=
    ⟨mat c.F, mat c.P, mat c.Pl, c.gap.toRat, mat c.L0, vec c.D0, mat c.LU, vec c.DU, LL, DL,
      mat c.LG, vec c.DG⟩
  let up := "the cost of the gain F"
  let low := "the lower bound Pl on every controller's cost"
  let gapS := s!"the gap {exactText cert.gap}"
  if cert.gap < 0 then throw s!"{gapS} is negative"
  checkDiag "D0" "P ≽ 0" (c.D0.toList.map RatLit.toRat)
  unless decide (Same cert.P (ldl cert.L₀ cert.D₀)) do
    throw "P ≽ 0 is not proved: P ≠ L0·diag(D0)·L0ᵀ"
  checkDiag "DU" up (c.DU.toList.map RatLit.toRat)
  unless decide (Same (LQRCertQ.upperMatrix G Q R cert.F cert.P) (ldl cert.LU cert.DU)) do
    throw s!"{up} is not proved to be at most xᵀPx: \
      P − (A+BF)ᵀP(A+BF) − Q − FᵀRF ≠ LU·diag(DU)·LUᵀ"
  checkDiag "DL" low (c.DL.toList.map RatLit.toRat)
  unless decide (Same (LQRCertQ.lowerMatrix G Q R cert.Pl) (ldl cert.LL cert.DL)) do
    throw s!"{low} is not proved: [[Q + AᵀPlA − Pl, AᵀPlB], [BᵀPlA, R + BᵀPlB]] ≠ \
      LL·diag(DL)·LLᵀ"
  checkDiag "DG" gapS (c.DG.toList.map RatLit.toRat)
  unless decide (Same (sub (smul (1 + cert.gap) cert.Pl) cert.P) (ldl cert.LG cert.DG)) do
    throw s!"{gapS} is not proved: the cost of F may be more than 1 + gap times the best \
      ((1 + gap)·Pl − P ≠ LG·diag(DG)·LGᵀ)"
  if h : cert.Valid G Q R then pure ⟨n, m, G, Q, R, cert, h⟩
  else throw "certificate invalid"

/-- `verifyLQR` of a certificate's JSON value. -/
def verifyLQROfJson (j : Json) : Except String VerifiedLQR := do
  verifyLQR (← fromJson? (α := LQRLit) j)

/-- Parse a JSON string and `verifyLQR` it. -/
def verifyLQRJson (s : String) : Except String VerifiedLQR := do
  verifyLQR (← fromJson? (α := LQRLit) (← Json.parse s))

end Parse

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ControlLQR

open Englib.Run Englib.Cert

/-- Checks `dlti-lqr` certificates. -/
def checkDltiLqr : KindCheck := .json fun j => do
  let V ← verifyLQROfJson j
  pure ("near-optimal",
    s!"  (the gain F is within the factor 1 + {exactText V.cert.gap} of the best: from every \
      starting state x0 it costs at most x0' P x0, and no input that brings the state to \
      rest costs less than x0' Pl x0; states = {V.n}, inputs = {V.m}; ",
    ["the model A, B is the real plant (an uncertain plant needs a robust certificate)",
      "the weights Q, R express what matters"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "dlti-lqr", check := checkDltiLqr,
    help :=
      "  kind = dlti-lqr: the state feedback u = F x costs at most x0' P x0 for the cost\n" ++
      "                          sum of x'Qx + u'Ru, and at most 1 + gap times the best\n" }]

end Englib.Cert.Kinds.ControlLQR
