/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Control.Passivity.Continuous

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

* `Cert.VerifiedPassivity.passive`: from rest,
  `ν Σ |w[k]|² + ρ Σ |z[k]|² ≤ 2 Σ w[k] · z[k]`.
* `Cert.VerifiedCTPassivity.passive`: over `ℝ`, from rest and for a continuous input,
  `ν ∫₀ᵀ |w|² + ρ ∫₀ᵀ |z|² ≤ 2 ∫₀ᵀ w · z`.

## Tags

certificate, passivity, positive-real lemma, supply rate, JSON
-/

@[expose] public section

open Englib.Run Matrix Englib.StateSpace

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
  n : ℕ
  /-- Number of inputs (and of outputs). -/
  m : ℕ
  /-- The system. -/
  G : StateSpace ℚ (Fin n) (Fin m) (Fin m)
  /-- The witness. -/
  cert : PassivityCert (Fin n) (Fin m) ℚ
  /-- **Proof** of validity. -/
  valid : cert.Valid G

/-- From rest, every input and horizon give
`ν Σ_{k<N} |w[k]|² + ρ Σ_{k<N} |z[k]|² ≤ 2 Σ_{k<N} w[k] · z[k]`. -/
theorem VerifiedPassivity.passive (V : VerifiedPassivity) (w : ℕ → Fin V.m → ℚ) (N : ℕ) :
    V.cert.nu * ∑ k ∈ Finset.range N, w k ⬝ᵥ w k +
        V.cert.rho * ∑ k ∈ Finset.range N, V.G.outputs 0 w k ⬝ᵥ V.G.outputs 0 w k ≤
      2 * ∑ k ∈ Finset.range N, w k ⬝ᵥ V.G.outputs 0 w k :=
  V.valid.passive w N

/-- A verified continuous-time passivity certificate. -/
structure VerifiedCTPassivity where
  /-- Number of states. -/
  n : ℕ
  /-- Number of inputs (and of outputs). -/
  m : ℕ
  /-- The system. -/
  G : StateSpace ℚ (Fin n) (Fin m) (Fin m)
  /-- The witness. -/
  cert : CTPassivityCert (Fin n) (Fin m) ℚ
  /-- **Proof** of validity. -/
  valid : cert.Valid G

/-- For the real system, from rest and for every continuous input `w` and horizon `T ≥ 0`,
`ν ∫₀ᵀ |w|² + ρ ∫₀ᵀ |z|² ≤ 2 ∫₀ᵀ w · z`. -/
theorem VerifiedCTPassivity.passive (V : VerifiedCTPassivity) {w : ℝ → Fin V.m → ℝ}
    (hwc : Continuous w) {x : ℝ → Fin V.n → ℝ} (hx : V.G.castRat.IsSolution w x)
    (h0 : x 0 = 0) {T : ℝ} (hT : 0 ≤ T) :
    (V.cert.nu : ℝ) * (∫ t in (0 : ℝ)..T, w t ⬝ᵥ w t) +
        (V.cert.rho : ℝ) *
          ∫ t in (0 : ℝ)..T, V.G.castRat.output (x t) (w t) ⬝ᵥ V.G.castRat.output (x t) (w t) ≤
      2 * ∫ t in (0 : ℝ)..T, w t ⬝ᵥ V.G.castRat.output (x t) (w t) :=
  V.valid.map_rat.passive hwc hx h0 hT

section Parse

/-- The parts shared by both kinds: shapes, the system, `P`, its factorisation, and the
factor and diagonal of the passivity matrix (states first, then inputs). -/
def passivityParts (c : PassivityLit) : Except String (Σ n m : ℕ,
    StateSpace ℚ (Fin n) (Fin m) (Fin m) × Matrix (Fin n) (Fin n) ℚ ×
    Matrix (Fin n) (Fin n) ℚ × (Fin n → ℚ) × Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℚ ×
    (Fin n ⊕ Fin m → ℚ)) := do
  let n := c.A.size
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
  let mat {r s : ℕ} (a : Array (Array RatLit)) : Matrix (Fin r) (Fin s) ℚ :=
    fun i j => entry a i j
  let idx : Fin n ⊕ Fin m → ℕ := Sum.elim (·.val) (n + ·.val)
  let D0 : Fin n → ℚ := fun i => vecEntry c.D0 i
  if let some i := (List.finRange n).find? (fun i => decide (D0 i < 0)) then
    throw s!"D0[{i}] is negative"
  if let some i := (List.range (n + m)).find? (fun i => decide ((vecEntry c.DM i) < 0)) then
    throw s!"DM[{i}] is negative"
  let P : Matrix (Fin n) (Fin n) ℚ := mat c.P
  let L0 : Matrix (Fin n) (Fin n) ℚ := mat c.L0
  unless decide (P = L0 * Matrix.diagonal D0 * L0ᵀ) do
    throw "P ≠ L0·diag(D0)·L0ᵀ"
  pure ⟨n, m, ⟨mat c.A, mat c.B, mat c.C, mat c.D⟩, P, L0, D0,
    fun i j => entry c.LM (idx i) (idx j), fun i => vecEntry c.DM (idx i)⟩

/-- A precise reason when the passivity matrix `M` has a negative diagonal entry (then no
factorisation with a nonnegative diagonal exists); `none` otherwise. -/
def passivityDiagnostic {n m : ℕ} (M : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℚ) :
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
  let cert : PassivityCert (Fin n) (Fin m) ℚ := ⟨P, c.nu.toRat, c.rho.toRat, L0, D0, LM, DM⟩
  let M := pasMatrix G P cert.nu cert.rho
  if let some e := passivityDiagnostic M then throw e
  unless decide (M = LM * Matrix.diagonal DM * LMᵀ) do
    throw "the passivity matrix of P, nu and rho ≠ LM·diag(DM)·LMᵀ (P does not prove \
      passivity with these excesses for this system)"
  if h : cert.Valid G then pure ⟨n, m, G, cert, h⟩
  else throw "certificate invalid"

/-- Validate a raw continuous-time passivity certificate. -/
def verifyCTPassivity (c : PassivityLit) : Except String VerifiedCTPassivity := do
  unless c.kind = "ctlti-passivity" do
    throw s!"kind: expected \"ctlti-passivity\", got \"{c.kind}\""
  let ⟨n, m, G, P, L0, D0, LM, DM⟩ ← passivityParts c
  let cert : CTPassivityCert (Fin n) (Fin m) ℚ :=
    ⟨P, c.nu.toRat, c.rho.toRat, L0, D0, LM, DM⟩
  let M := ctPasMatrix G P cert.nu cert.rho
  if let some e := passivityDiagnostic M then throw e
  unless decide (M = LM * Matrix.diagonal DM * LMᵀ) do
    throw "the passivity matrix of P, nu and rho ≠ LM·diag(DM)·LMᵀ (P does not prove \
      passivity with these excesses for this system)"
  if h : cert.Valid G then pure ⟨n, m, G, cert, h⟩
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
  let res : Except String (ℚ × ℚ × ℕ × ℕ) :=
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
