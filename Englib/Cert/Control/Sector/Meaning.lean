/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.Sector
public import Englib.Control.Sector

/-!
# Certificates: stability for every nonlinearity in a sector: what they mean

The theorems about verified `dlti-sector` certificates (`Englib.Cert.Control.Sector`) that need
Mathlib: the checker's light system and certificate (`LureQ`, `SectorCertQ`) are the model's
(`SectorCertQ.valid_iff`), so the model's theorems hold for them.

## Main statements

* `Cert.VerifiedSector.valid_model`: the certificate is valid for the model.
* `Cert.VerifiedSector.sq_le_inv`: `x[k]ᵢ² ≤ (P⁻¹)ᵢᵢ ρᵏ V(x[0])` for every such motion.
* `Cert.VerifiedSector.tendsto_zero`: every such motion goes to `0`.
-/

@[expose] public section

open Englib.Run Matrix

namespace Englib.Cert

/-- The verified certificate is valid for the model's system (`Lure.SectorCert.Valid`). -/
theorem VerifiedSector.valid_model (V : VerifiedSector) : V.cert.toCert.Valid V.G.toLure :=
  SectorCertQ.valid_iff.1 V.valid

/-- `Pinv` is the inverse of `P`, as Mathlib matrices. -/
theorem VerifiedSector.Pinv_model (V : VerifiedSector) :
    V.cert.toCert.P * MatQ.asMat V.Pinv = 1 := by
  have h := MatQ.same_iff.1 V.Pinv_spec
  rw [MatQ.mul_eq, MatQ.one_eq] at h
  exact h

/-- Every motion `x[k+1] = A x[k] + B φ[k]` whose nonlinearities stay in their sectors obeys
`x[k]ᵢ² ≤ (P⁻¹)ᵢᵢ ρᵏ V(x[0])`, whatever the nonlinearity (it may change with time). -/
theorem VerifiedSector.sq_le_inv (V : VerifiedSector) {x : ℕ → Fin V.n → ℚ}
    {φ : ℕ → Fin V.m → ℚ} (hx : ∀ k, x (k + 1) = V.G.toLure.step (x k) (φ k))
    (hφ : ∀ k i, InSector (V.cert.a i) (V.cert.b i) ((V.G.toLure.C *ᵥ x k) i) (φ k i)) (k : ℕ)
    (i : Fin V.n) :
    x k i ^ 2 ≤ V.Pinv i i * (V.cert.rho ^ k * quadForm (MatQ.asMat V.cert.P) (x 0)) :=
  V.valid_model.sq_le_inv V.Pinv_model hx hφ k i

/-- Every such motion goes to `0`. -/
theorem VerifiedSector.tendsto_zero (V : VerifiedSector) {x : ℕ → Fin V.n → ℚ}
    {φ : ℕ → Fin V.m → ℚ} (hx : ∀ k, x (k + 1) = V.G.toLure.step (x k) (φ k))
    (hφ : ∀ k i, InSector (V.cert.a i) (V.cert.b i) ((V.G.toLure.C *ᵥ x k) i) (φ k i))
    (i : Fin V.n) : Filter.Tendsto (fun k => x k i) Filter.atTop (nhds 0) :=
  V.valid_model.tendsto_zero hx hφ i

end Englib.Cert
