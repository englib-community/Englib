/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.HTwo
public import Englib.Control.HTwo.Continuous

/-!
# `H₂` certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedH2.impulse_energy_le`.
* `Cert.VerifiedCTH2.impulse_energy_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert Matrix Englib.StateSpace

namespace Englib.Cert

/-- The impulse responses from rest have total energy at most `ν`, over every horizon. -/
theorem VerifiedH2.impulse_energy_le (V : VerifiedH2) (N : ℕ) :
    ∑ j, ∑ k ∈ Finset.range N,
      V.G.toDLTI.outputs 0 (impulse j) k ⬝ᵥ V.G.toDLTI.outputs 0 (impulse j) k ≤ V.cert.nu :=
  (H2CertQ.valid_iff.1 V.valid).impulse_energy_le N

/-- For the real system, the free motions `x_j` that start at `B e_j` (the impulse
responses) have `Σ_j ∫₀ᵀ |C x_j|² ≤ ν` for every `T ≥ 0`. -/
theorem VerifiedCTH2.impulse_energy_le (V : VerifiedCTH2) {x : Fin V.m → ℝ → Fin V.n → ℝ}
    (hx : ∀ j t, HasDerivAt (x j) (V.G.toDLTI.castRat.A *ᵥ x j t) t)
    (h0 : ∀ j, x j 0 = V.G.toDLTI.castRat.B *ᵥ Pi.single j 1) {T : ℝ} (hT : 0 ≤ T) :
    ∑ j, ∫ t in (0 : ℝ)..T,
      (V.G.toDLTI.castRat.C *ᵥ x j t) ⬝ᵥ (V.G.toDLTI.castRat.C *ᵥ x j t) ≤ (V.cert.nu : ℝ) :=
  (H2CertQ.CTValid_iff.1 V.valid).map_rat.impulse_energy_le hx h0 hT

end Englib.Cert
