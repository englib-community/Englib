/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.Passivity
public import Englib.Control.Passivity.Continuous

/-!
# Passivity certificates: what they mean

The theorems about verified `dlti-passivity` and `ctlti-passivity` certificates
(`Englib.Cert.Control.Passivity`) that need Mathlib. The checker's certificate over `Rat` is the
model's (`PassivityCertQ.valid_iff`, `PassivityCertQ.validCT_iff`), so the model's theorems hold
for it.

## Main statements

* `Cert.VerifiedPassivity.passive`: from rest,
  `ν Σ |w|² + ρ Σ |z|² ≤ 2 Σ w · z`.
* `Cert.VerifiedCTPassivity.passive`: the same with integrals, for the real system.
-/

@[expose] public section

open Matrix Englib.StateSpace

namespace Englib.Cert

/-- The verified certificate is valid for the model (`PassivityCert.Valid`). -/
theorem VerifiedPassivity.valid_model (V : VerifiedPassivity) :
    V.cert.toCert.Valid V.G.toDLTI :=
  PassivityCertQ.valid_iff.1 V.valid

/-- From rest, every input and horizon give
`ν Σ_{k<N} |w[k]|² + ρ Σ_{k<N} |z[k]|² ≤ 2 Σ_{k<N} w[k] · z[k]`. -/
theorem VerifiedPassivity.passive (V : VerifiedPassivity) (w : ℕ → Fin V.m → ℚ) (N : ℕ) :
    V.cert.nu * ∑ k ∈ Finset.range N, w k ⬝ᵥ w k +
        V.cert.rho * ∑ k ∈ Finset.range N, V.G.toDLTI.outputs 0 w k ⬝ᵥ V.G.toDLTI.outputs 0 w k ≤
      2 * ∑ k ∈ Finset.range N, w k ⬝ᵥ V.G.toDLTI.outputs 0 w k :=
  V.valid_model.passive w N

/-- The verified certificate is valid for the model (`CTPassivityCert.Valid`). -/
theorem VerifiedCTPassivity.valid_model (V : VerifiedCTPassivity) :
    V.cert.toCTCert.Valid V.G.toDLTI :=
  PassivityCertQ.validCT_iff.1 V.valid

/-- For the real system, from rest and for every continuous input `w` and horizon `T ≥ 0`,
`ν ∫₀ᵀ |w|² + ρ ∫₀ᵀ |z|² ≤ 2 ∫₀ᵀ w · z`. -/
theorem VerifiedCTPassivity.passive (V : VerifiedCTPassivity) {w : ℝ → Fin V.m → ℝ}
    (hwc : Continuous w) {x : ℝ → Fin V.n → ℝ} (hx : V.G.toDLTI.castRat.IsSolution w x)
    (h0 : x 0 = 0) {T : ℝ} (hT : 0 ≤ T) :
    (V.cert.nu : ℝ) * (∫ t in (0 : ℝ)..T, w t ⬝ᵥ w t) +
        (V.cert.rho : ℝ) *
          ∫ t in (0 : ℝ)..T, V.G.toDLTI.castRat.output (x t) (w t) ⬝ᵥ V.G.toDLTI.castRat.output
              (x t) (w t) ≤
      2 * ∫ t in (0 : ℝ)..T, w t ⬝ᵥ V.G.toDLTI.castRat.output (x t) (w t) :=
  V.valid_model.map_rat.passive hwc hx h0 hT

end Englib.Cert
