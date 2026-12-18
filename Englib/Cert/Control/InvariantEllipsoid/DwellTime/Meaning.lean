/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.InvariantEllipsoid.DwellTime
public import Englib.Control.InvariantEllipsoid.DwellTime

/-!
# Dwell-time certificates with disturbances: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedDisturbedDwell.sq_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert Matrix Englib.StateSpace

namespace Englib.Cert

/-- `P_m · Q_m = 1`, in Mathlib's words. -/
theorem VerifiedDisturbedDwell.hQ' (V : VerifiedDisturbedDwell) (j : Fin V.r) :
    V.cert.toCert.P j * MatQ.asMat (V.Q j) = 1 := by
  have h := MatQ.same_iff.1 (V.hQ j)
  rw [MatQ.mul_eq, MatQ.one_eq] at h
  exact h

/-- From `V_{s(0)}(x[0]) ≤ level`, for every switching sequence with dwell time `dwell` and
every disturbance with `|w[k]|² ≤ mu`, `x[k]ᵢ² ≤ (P_{s(k)}⁻¹)ᵢᵢ · jump · level`. -/
theorem VerifiedDisturbedDwell.sq_le (V : VerifiedDisturbedDwell) {s : ℕ → Fin V.r}
    {x : ℕ → Fin V.n → ℚ} {w : ℕ → Fin V.m → ℚ}
    (hx : ∀ k, x (k + 1) = (V.G (s k)).toDLTI.step (x k) (w k)) (hw : ∀ k, w k ⬝ᵥ w k ≤ V.cert.mu)
    (hs : HasDwellTime s V.cert.dwell)
    (h0 : quadForm (V.cert.toCert.P (s 0)) (x 0) ≤ V.cert.level)
    (k : ℕ) (i : Fin V.n) : x k i ^ 2 ≤ V.Q (s k) i i * (V.cert.jump * V.cert.level) :=
  (DisturbedDwellCertQ.valid_iff.1 V.valid).sq_le_inv V.hQ' hx hw hs h0 k i

end Englib.Cert
