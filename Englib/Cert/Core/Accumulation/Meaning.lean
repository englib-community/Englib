/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Accumulation
public import Englib.Core.Accumulation

/-!
# Error accumulation certificates: what they prove

## Main statements

* `Cert.VerifiedErrorAccumulation.le`: every error sequence with the certificate's
  amplification, error per step and initial error stays within the claimed bound.
-/

@[expose] public section

namespace Englib.Cert.VerifiedErrorAccumulation

variable (V : VerifiedErrorAccumulation)

/-- **What the certificate proves**: every error `e` with `e₀ ≤ initial` and
`e_{t+1} ≤ amplification · e_t + perStep` at each step stays within the claimed bound, at every
step up to `steps`, or at every step if `steps` is not given. It does not prove that a given
computation has this amplification and error per step. -/
theorem le {e : ℕ → ℝ} (he0 : e 0 ≤ V.e0) (hstep : ∀ t, e (t + 1) ≤ V.L * e t + V.δ) (t : ℕ)
    (ht : ∀ k, V.steps = some k → t ≤ k) : e t ≤ V.bound :=
  (Accumulation.accumUp_spec V.herr he0 hstep t ht).trans (by exact_mod_cast V.hle)

end Englib.Cert.VerifiedErrorAccumulation
