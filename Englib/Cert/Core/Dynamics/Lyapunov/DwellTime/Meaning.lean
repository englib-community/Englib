/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Dynamics.Lyapunov.DwellTime
public import Englib.Core.Dynamics.Lyapunov.DwellTime

/-!
# Dwell-time certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedDwellTime.decay_of_dwell`.
-/

@[expose] public section

open Englib.Run Englib.Cert Matrix

namespace Englib.Cert

/-- For every switching sequence whose switches are at least `dwell` steps apart,
`V_{s(k)}(x[k]) ≤ jump · θ^{⌊k/dwell⌋} V_{s(0)}(x[0])`. -/
theorem VerifiedDwellTime.decay_of_dwell (V : VerifiedDwellTime) {s : ℕ → Fin V.m}
    {x : ℕ → Fin V.n → ℚ} (hx : ∀ k, x (k + 1) = MatQ.asMat (V.A (s k)) *ᵥ x k)
    (hs : HasDwellTime s V.cert.dwell) (k : ℕ) :
    quadForm (V.cert.toCert.P (s k)) (x k) ≤
      V.cert.jump * V.cert.toCert.theta ^ (k / V.cert.dwell) *
        quadForm (V.cert.toCert.P (s 0)) (x 0) :=
  (StateSpace.DwellTimeCertQ.valid_iff.1 V.valid).decay_of_dwell hx hs k

end Englib.Cert
