/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.HInfinity
public import Englib.Control.SmallGain

/-!
# Small-gain certificates (JSON)

A `dlti-small-gain` certificate claims that two systems in a loop, `w₁ = z₂ + r₁`,
`w₂ = z₁ + r₂`, cannot build up energy: each has a bounded-real certificate
(`dlti-bounded-real`), with gains `γ₁`, `γ₂`, and `γ₁²γ₂² < 1` (`Englib.Control.SmallGain`).

```json
{ "kind": "dlti-small-gain",
  "first": { "kind": "dlti-bounded-real", "A": ..., "B": ..., "C": ..., "D": ..., ... },
  "second": { "kind": "dlti-bounded-real", ... } }
```

The outputs of each system are the inputs of the other: the first has `m` inputs and `p`
outputs, the second `p` inputs and `m` outputs.

## Main definitions

* `Cert.SmallGainLit`, `Cert.VerifiedSmallGain`, `Cert.verifySmallGain`,
  `Cert.verifySmallGainJson`.

## Main statements

* `Cert.VerifiedSmallGain.free`: without outside inputs,
  `(1 − γ₁²γ₂²) Σ |z₁|² ≤ V₁(x₁₀) + γ₁² V₂(x₂₀)` over every horizon.
* `Cert.VerifiedSmallGain.energy_le`: with outside inputs, the bound of `small_gain`.

## Tags

certificate, small-gain theorem, robust stability, JSON
-/

@[expose] public section

open Englib.Run Matrix Englib.StateSpace

namespace Englib.Cert

/-- Raw (untrusted) small-gain certificate: two bounded-real certificates. -/
structure SmallGainLit where
  /-- `"dlti-small-gain"`. -/
  kind : String
  /-- The first system and its gain. -/
  first : BoundedRealLit
  /-- The second system and its gain. -/
  second : BoundedRealLit
  deriving FromJson, ToJson, Repr

/-- A verified small-gain certificate. -/
structure VerifiedSmallGain where
  /-- States of the first system. -/
  n₁ : ℕ
  /-- States of the second system. -/
  n₂ : ℕ
  /-- Inputs of the first system (outputs of the second). -/
  m : ℕ
  /-- Outputs of the first system (inputs of the second). -/
  p : ℕ
  /-- The first system. -/
  G₁ : StateSpace ℚ (Fin n₁) (Fin m) (Fin p)
  /-- The second system. -/
  G₂ : StateSpace ℚ (Fin n₂) (Fin p) (Fin m)
  /-- Its witness. -/
  c₁ : BoundedRealCert (Fin n₁) (Fin m) ℚ
  /-- Its witness. -/
  c₂ : BoundedRealCert (Fin n₂) (Fin p) ℚ
  /-- **Proof** of the first gain. -/
  valid₁ : c₁.Valid G₁
  /-- **Proof** of the second gain. -/
  valid₂ : c₂.Valid G₂
  /-- `γ₁² ≥ 0`. -/
  nonneg₁ : 0 ≤ c₁.gamma2
  /-- `γ₂² ≥ 0`. -/
  nonneg₂ : 0 ≤ c₂.gamma2
  /-- **Proof** that the loop gain is below one. -/
  small : c₁.gamma2 * c₂.gamma2 < 1

/-- Without outside inputs, `(1 − γ₁²γ₂²) Σ |z₁|² ≤ V₁(x₁₀) + γ₁² V₂(x₂₀)`, with
`1 − γ₁²γ₂² > 0`: from rest, the outputs stay zero. -/
theorem VerifiedSmallGain.free (V : VerifiedSmallGain) (x₁₀ : Fin V.n₁ → ℚ)
    (x₂₀ : Fin V.n₂ → ℚ) {w₁ : ℕ → Fin V.m → ℚ} {w₂ : ℕ → Fin V.p → ℚ}
    (hw₁ : ∀ k, w₁ k = V.G₂.outputs x₂₀ w₂ k) (hw₂ : ∀ k, w₂ k = V.G₁.outputs x₁₀ w₁ k)
    (N : ℕ) :
    (1 - V.c₁.gamma2 * V.c₂.gamma2) *
        ∑ k ∈ Finset.range N, V.G₁.outputs x₁₀ w₁ k ⬝ᵥ V.G₁.outputs x₁₀ w₁ k ≤
      quadForm V.c₁.P x₁₀ + V.c₁.gamma2 * quadForm V.c₂.P x₂₀ :=
  small_gain_free V.valid₁ V.valid₂ V.nonneg₁ x₁₀ x₂₀ hw₁ hw₂ N

/-- With outside inputs `r₁`, `r₂`, for every `ε > 0`: the bound of `small_gain`. -/
theorem VerifiedSmallGain.energy_le (V : VerifiedSmallGain) {ε : ℚ} (hε : 0 < ε)
    (x₁₀ : Fin V.n₁ → ℚ) (x₂₀ : Fin V.n₂ → ℚ) {w₁ r₁ : ℕ → Fin V.m → ℚ}
    {w₂ r₂ : ℕ → Fin V.p → ℚ}
    (hw₁ : ∀ k, w₁ k = V.G₂.outputs x₂₀ w₂ k + r₁ k)
    (hw₂ : ∀ k, w₂ k = V.G₁.outputs x₁₀ w₁ k + r₂ k) (N : ℕ) :
    (1 - V.c₁.gamma2 * V.c₂.gamma2 * (1 + ε) ^ 2) *
        ∑ k ∈ Finset.range N, V.G₁.outputs x₁₀ w₁ k ⬝ᵥ V.G₁.outputs x₁₀ w₁ k ≤
      quadForm V.c₁.P x₁₀ + V.c₁.gamma2 * (1 + ε) * quadForm V.c₂.P x₂₀ +
        V.c₁.gamma2 * (1 + 1 / ε) * ∑ k ∈ Finset.range N, r₁ k ⬝ᵥ r₁ k +
        V.c₁.gamma2 * V.c₂.gamma2 * (1 + ε) * (1 + 1 / ε) *
          ∑ k ∈ Finset.range N, r₂ k ⬝ᵥ r₂ k :=
  small_gain V.valid₁ V.valid₂ V.nonneg₁ V.nonneg₂ hε x₁₀ x₂₀ hw₁ hw₂ N

section Parse

/-- The system and the witness of a bounded-real literal, with given input and output counts
(after `verifyBoundedReal` has accepted it, so the shapes are right). -/
def brParts (c : BoundedRealLit) (n m p : ℕ) :
    StateSpace ℚ (Fin n) (Fin m) (Fin p) × BoundedRealCert (Fin n) (Fin m) ℚ :=
  let mat {r s : ℕ} (a : Array (Array RatLit)) : Matrix (Fin r) (Fin s) ℚ :=
    fun i j => entry a i j
  let idx : Fin n ⊕ Fin m → ℕ := Sum.elim (·.val) (n + ·.val)
  (⟨mat c.A, mat c.B, mat c.C, mat c.D⟩,
    { P := mat c.P, gamma2 := c.gamma2.toRat, L₀ := mat c.L0,
      D₀ := fun i => vecEntry c.D0 i, L := fun i j => entry c.LM (idx i) (idx j),
      D := fun i => vecEntry c.DM (idx i) })

/-- Validate a raw small-gain certificate. -/
def verifySmallGain (c : SmallGainLit) : Except String VerifiedSmallGain := do
  unless c.kind = "dlti-small-gain" do
    throw s!"kind: expected \"dlti-small-gain\", got \"{c.kind}\""
  let V₁ ← (verifyBoundedReal c.first).mapError (s!"first system: " ++ ·)
  let V₂ ← (verifyBoundedReal c.second).mapError (s!"second system: " ++ ·)
  unless V₁.p = V₂.m ∧ V₂.p = V₁.m do
    throw s!"the systems do not close a loop: the first has {V₁.m} input(s) and {V₁.p} \
      output(s), the second {V₂.m} input(s) and {V₂.p} output(s) (each must read the other's \
      outputs)"
  let q := V₁.cert.gamma2 * V₂.cert.gamma2
  unless q < 1 do
    throw s!"the loop gain is not below one: γ₁²γ₂² = {exactText q}, so a signal may come \
      back round the loop as large as it left (the small-gain theorem needs γ₁γ₂ < 1)"
  let (G₁, c₁) := brParts c.first V₁.n V₁.m V₁.p
  let (G₂, c₂) := brParts c.second V₂.n V₁.p V₁.m
  if h : c₁.Valid G₁ ∧ c₂.Valid G₂ ∧ 0 ≤ c₁.gamma2 ∧ 0 ≤ c₂.gamma2 ∧
      c₁.gamma2 * c₂.gamma2 < 1 then
    pure ⟨V₁.n, V₂.n, V₁.m, V₁.p, G₁, G₂, c₁, c₂, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  else throw "certificate invalid (internal)"

/-- Parse a JSON string and `verifySmallGain` it. -/
def verifySmallGainJson (s : String) : Except String VerifiedSmallGain := do
  verifySmallGain (← fromJson? (α := SmallGainLit) (← Json.parse s))

end Parse

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ControlSmallGain

open Englib.Run Englib.Cert

/-- Checks `dlti-small-gain` certificates. -/
def checkDltiSmallGain : KindCheck := .simple fun contents => do
  let V ← verifySmallGainJson contents
  let sq (r : ℚ) : Float := Float.sqrt (Float.ofInt r.num / Float.ofNat r.den)
  pure ("loop-gain-below-one",
    s!"  (gains γ₁ ≤ {sq V.c₁.gamma2} and γ₂ ≤ {sq V.c₂.gamma2}, loop gain \
      γ₁γ₂ ≤ {sq (V.c₁.gamma2 * V.c₂.gamma2)} < 1: the loop cannot build up energy, and from \
      rest without outside inputs its outputs stay zero; ",
    ["each model is the real system, or the second bounds every error the first leaves \
        out (its gain from tests or a model of the neglected dynamics)",
      "the loop has a solution (with direct feedthroughs in both systems)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "dlti-small-gain", check := checkDltiSmallGain,
    help :=
      "  kind = dlti-small-gain: two systems in a loop, each with a proved energy gain,\n" ++
      "                          gamma1 gamma2 < 1: the loop cannot build up energy\n" }]

end Englib.Cert.Kinds.ControlSmallGain
