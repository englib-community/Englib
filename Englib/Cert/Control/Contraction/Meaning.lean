/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.Contraction
public import Englib.Cert.Control.Sector.Meaning
public import Englib.Control.Contraction

/-!
# Contraction certificates: what they mean

The theorem about verified `dlti-contraction` certificates (`Englib.Cert.Control.Contraction`)
that needs Mathlib.

## Main statements

* `Cert.VerifiedSector.contract_sq_le`: every state of the difference of two motions,
  `(x[k] − y[k])ᵢ² ≤ ρᵏ V(x[0] − y[0]) / ε`.
-/

@[expose] public section

open Matrix

namespace Englib.Cert

/-- Two motions with the same input, whose nonlinearities have slopes within the certificate's
bounds, approach each other: `(x[k] − y[k])ᵢ² ≤ ρᵏ V(x[0] − y[0]) / ε`. -/
theorem VerifiedSector.contract_sq_le (V : VerifiedSector) {f : ℕ → Fin V.m → ℚ → ℚ}
    (hf : ∀ k i, Contraction.SlopeIn (V.cert.a i) (V.cert.b i) (f k i))
    {d : ℕ → Fin V.n → ℚ} {x y : ℕ → Fin V.n → ℚ}
    (hx : ∀ k, x (k + 1) = V.G.toLure.A *ᵥ x k + V.G.toLure.B *ᵥ (fun i => f k i
        ((V.G.toLure.C *ᵥ x k) i)) + d k)
    (hy : ∀ k, y (k + 1) = V.G.toLure.A *ᵥ y k + V.G.toLure.B *ᵥ (fun i => f k i
        ((V.G.toLure.C *ᵥ y k) i)) + d k)
    (k : ℕ) (i : Fin V.n) :
    (x k i - y k i) ^ 2 ≤ V.cert.rho ^ k * quadForm (MatQ.asMat V.cert.P)
        (x 0 - y 0) / V.cert.eps :=
  V.valid_model.contract_sq_le hf hx hy k i

end Englib.Cert
