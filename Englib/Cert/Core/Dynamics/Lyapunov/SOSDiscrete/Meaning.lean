/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Dynamics.Lyapunov.SOSDiscrete
public import Englib.Core.Dynamics.Lyapunov.SOSDiscrete

/-!
# SOSDiscrete: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedDTSOS.sq_le`.
* `Cert.VerifiedDTSOS.tendsto_zero`.
-/

@[expose] public section

open Englib.Run Englib.Cert Englib.MvPoly

namespace Englib.Cert

/-- Every motion `x[k+1] = f(x[k])` that starts with `V(x[0]) ≤ c` (any start when there is
no multiplier) obeys `x[k]ᵢ² ≤ ρᵏ V(x[0]) / ε`. -/
theorem VerifiedDTSOS.sq_le (W : VerifiedDTSOS) {x : ℕ → Fin W.n → ℝ}
    (hx : ∀ k, x (k + 1) = stepMap W.f (x k))
    (h0 : ev W.cert.V (env (x 0)) ≤ W.cert.level ∨ W.m₃ = 0) (k : ℕ) (i : Fin W.n) :
    x k i ^ 2 ≤ (W.cert.rho : ℝ) ^ k * ev W.cert.V (env (x 0)) / W.cert.eps :=
  (DTSOSCertQ.valid_iff.1 W.valid).sq_le hx h0 k i

/-- When `ρ < 1`, every such motion goes to `0`. -/
theorem VerifiedDTSOS.tendsto_zero (W : VerifiedDTSOS) (hr : W.cert.rho < 1)
    {x : ℕ → Fin W.n → ℝ} (hx : ∀ k, x (k + 1) = stepMap W.f (x k))
    (h0 : ev W.cert.V (env (x 0)) ≤ W.cert.level ∨ W.m₃ = 0) (i : Fin W.n) :
    Filter.Tendsto (fun k => x k i) Filter.atTop (nhds 0) :=
  (DTSOSCertQ.valid_iff.1 W.valid).tendsto_zero hr hx h0 i

end Englib.Cert
