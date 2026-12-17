/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.LQR
public import Englib.Control.LQR

/-!
# Optimal-control certificates: what they mean

The theorems about verified `dlti-lqr` certificates (`Englib.Cert.Control.LQR`) that need
Mathlib. The checker's certificate over `Rat` is the model's (`LQRCertQ.valid_iff`), so the
model's theorems hold for it. Matrices are the checker's functions seen as Mathlib's
(`MatQ.asMat`).

## Main statements

* `Cert.VerifiedLQR.cost_le`: the cost of `F` from `x₀` is at most `x₀ᵀ P x₀`.
* `Cert.VerifiedLQR.cost_le_gap_of_rest`: at most `1 + gap` times the cost of any input
  sequence that brings the state to rest.
-/

@[expose] public section

open Matrix Englib.StateSpace

namespace Englib.Cert

/-- The verified certificate is valid for the model (`LQRCert.Valid`). -/
theorem VerifiedLQR.valid_model (V : VerifiedLQR) :
    V.cert.toCert.Valid V.G.toDLTI (MatQ.asMat V.Q) (MatQ.asMat V.R) :=
  LQRCertQ.valid_iff.1 V.valid

/-- The state feedback costs at most `x₀ᵀ P x₀` from `x₀`, over every horizon. -/
theorem VerifiedLQR.cost_le (V : VerifiedLQR) (x₀ : Fin V.n → ℚ) (N : ℕ) :
    cost V.G.toDLTI (MatQ.asMat V.Q) (MatQ.asMat V.R) x₀
        (fbInput V.G.toDLTI V.cert.toCert.F x₀) N ≤ quadForm V.cert.toCert.P x₀ :=
  V.valid_model.cost_le x₀ N

/-- The state feedback costs at most `1 + gap` times any input sequence that brings the state
to rest. -/
theorem VerifiedLQR.cost_le_gap_of_rest (V : VerifiedLQR) (x₀ : Fin V.n → ℚ)
    (u : ℕ → Fin V.m → ℚ) {M : ℕ} (hM : V.G.toDLTI.traj x₀ u M = 0) (N : ℕ) :
    cost V.G.toDLTI (MatQ.asMat V.Q) (MatQ.asMat V.R) x₀
        (fbInput V.G.toDLTI V.cert.toCert.F x₀) N ≤
      (1 + V.cert.gap) * cost V.G.toDLTI (MatQ.asMat V.Q) (MatQ.asMat V.R) x₀ u M :=
  V.valid_model.cost_le_gap_of_rest x₀ u hM N

end Englib.Cert
