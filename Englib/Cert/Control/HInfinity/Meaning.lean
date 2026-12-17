/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.HInfinity
public import Englib.Control.HInfinity

/-!
# Bounded-real certificates: what they mean

The theorems about verified `dlti-bounded-real` certificates (`Englib.Cert.Control.HInfinity`)
that need Mathlib. The checker's certificate over `Rat` is the model's
(`BoundedRealCertQ.valid_iff`), so the model's theorems hold for it.

## Main statements

* `Cert.VerifiedBoundedReal.gain_le`: from rest, `Σ_{k<N} |z[k]|² ≤ γ² Σ_{k<N} |w[k]|²`.
* `Cert.VerifiedBoundedReal.energy_le`: from any start, with `V(x[0])` added.
-/

@[expose] public section

open Matrix Englib.StateSpace

namespace Englib.Cert

/-- The verified certificate is valid for the model (`BoundedRealCert.Valid`). -/
theorem VerifiedBoundedReal.valid_model (V : VerifiedBoundedReal) :
    V.cert.toCert.Valid V.G.toDLTI :=
  BoundedRealCertQ.valid_iff.1 V.valid

/-- From rest, every disturbance and every horizon give
`Σ_{k<N} |z[k]|² ≤ γ² Σ_{k<N} |w[k]|²`: the energy gain is at most `γ`. -/
theorem VerifiedBoundedReal.gain_le (V : VerifiedBoundedReal) (w : ℕ → Fin V.m → ℚ) (N : ℕ) :
    ∑ k ∈ Finset.range N, V.G.toDLTI.outputs 0 w k ⬝ᵥ V.G.toDLTI.outputs 0 w k ≤
      V.cert.gamma2 * ∑ k ∈ Finset.range N, w k ⬝ᵥ w k :=
  V.valid_model.gain_le w N

/-- From any starting state `x₀`, the same with the stored energy `V(x₀)` added. -/
theorem VerifiedBoundedReal.energy_le (V : VerifiedBoundedReal) (x₀ : Fin V.n → ℚ)
    (w : ℕ → Fin V.m → ℚ) (N : ℕ) :
    ∑ k ∈ Finset.range N, V.G.toDLTI.outputs x₀ w k ⬝ᵥ V.G.toDLTI.outputs x₀ w k ≤
      quadForm V.cert.toCert.P x₀ + V.cert.gamma2 * ∑ k ∈ Finset.range N, w k ⬝ᵥ w k :=
  V.valid_model.energy_le x₀ w N

end Englib.Cert
