/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.SmallGain
public import Englib.Cert.Control.HInfinity.Meaning
public import Englib.Control.SmallGain

/-!
# Small-gain certificates: what they mean

The theorems about verified `dlti-small-gain` certificates (`Englib.Cert.Control.SmallGain`)
that need Mathlib. The checker's two bounded-real certificates over `Rat` are the model's
(`BoundedRealCertQ.valid_iff`), so the small-gain theorem holds for them.

## Main statements

* `Cert.VerifiedSmallGain.free`: without outside inputs, from rest, the outputs stay zero.
* `Cert.VerifiedSmallGain.energy_le`: with outside inputs, a bound on the output energy.
-/

@[expose] public section

open Matrix Englib.StateSpace

namespace Englib.Cert

/-- The first certificate is valid for the model. -/
theorem VerifiedSmallGain.valid₁_model (V : VerifiedSmallGain) :
    V.c₁.toCert.Valid V.G₁.toDLTI :=
  BoundedRealCertQ.valid_iff.1 V.valid₁

/-- The second certificate is valid for the model. -/
theorem VerifiedSmallGain.valid₂_model (V : VerifiedSmallGain) :
    V.c₂.toCert.Valid V.G₂.toDLTI :=
  BoundedRealCertQ.valid_iff.1 V.valid₂

/-- Without outside inputs, `(1 − γ₁²γ₂²) Σ |z₁|² ≤ V₁(x₁₀) + γ₁² V₂(x₂₀)`, with
`1 − γ₁²γ₂² > 0`: from rest, the outputs stay zero. -/
theorem VerifiedSmallGain.free (V : VerifiedSmallGain) (x₁₀ : Fin V.n₁ → ℚ)
    (x₂₀ : Fin V.n₂ → ℚ) {w₁ : ℕ → Fin V.m → ℚ} {w₂ : ℕ → Fin V.p → ℚ}
    (hw₁ : ∀ k, w₁ k = V.G₂.toDLTI.outputs x₂₀ w₂ k)
        (hw₂ : ∀ k, w₂ k = V.G₁.toDLTI.outputs x₁₀ w₁ k)
    (N : ℕ) :
    (1 - V.c₁.gamma2 * V.c₂.gamma2) *
        ∑ k ∈ Finset.range N, V.G₁.toDLTI.outputs x₁₀ w₁ k ⬝ᵥ V.G₁.toDLTI.outputs x₁₀ w₁ k ≤
      quadForm V.c₁.toCert.P x₁₀ + V.c₁.gamma2 * quadForm V.c₂.toCert.P x₂₀ :=
  small_gain_free V.valid₁_model V.valid₂_model V.nonneg₁ x₁₀ x₂₀ hw₁ hw₂ N

/-- With outside inputs `r₁`, `r₂`, for every `ε > 0`: the bound of `small_gain`. -/
theorem VerifiedSmallGain.energy_le (V : VerifiedSmallGain) {ε : ℚ} (hε : 0 < ε)
    (x₁₀ : Fin V.n₁ → ℚ) (x₂₀ : Fin V.n₂ → ℚ) {w₁ r₁ : ℕ → Fin V.m → ℚ}
    {w₂ r₂ : ℕ → Fin V.p → ℚ}
    (hw₁ : ∀ k, w₁ k = V.G₂.toDLTI.outputs x₂₀ w₂ k + r₁ k)
    (hw₂ : ∀ k, w₂ k = V.G₁.toDLTI.outputs x₁₀ w₁ k + r₂ k) (N : ℕ) :
    (1 - V.c₁.gamma2 * V.c₂.gamma2 * (1 + ε) ^ 2) *
        ∑ k ∈ Finset.range N, V.G₁.toDLTI.outputs x₁₀ w₁ k ⬝ᵥ V.G₁.toDLTI.outputs x₁₀ w₁ k ≤
      quadForm V.c₁.toCert.P x₁₀ + V.c₁.gamma2 * (1 + ε) * quadForm V.c₂.toCert.P x₂₀ +
        V.c₁.gamma2 * (1 + 1 / ε) * ∑ k ∈ Finset.range N, r₁ k ⬝ᵥ r₁ k +
        V.c₁.gamma2 * V.c₂.gamma2 * (1 + ε) * (1 + 1 / ε) *
          ∑ k ∈ Finset.range N, r₂ k ⬝ᵥ r₂ k :=
  small_gain V.valid₁_model V.valid₂_model V.nonneg₁ V.nonneg₂ hε x₁₀ x₂₀ hw₁ hw₂ N

end Englib.Cert
