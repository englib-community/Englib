/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Dynamics.Lyapunov.SOS
public import Englib.Core.Dynamics.Lyapunov.SOS

/-!
# SOS: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedSOSLyapunov.sq_le`.
* `Cert.VerifiedSOSLyapunov.tendsto_zero`.
* `Cert.VerifiedSOSRegion.sq_le`.
* `Cert.VerifiedSOSRegion.tendsto_zero`.
-/

@[expose] public section

open Englib.Run Englib.Cert Englib.MvPoly

namespace Englib.Cert

/-- Every motion `ẋ(t) = f(x(t))` (defined for every `t`) obeys
`x(t)ᵢ² ≤ e^{−2αt} V(x(0)) / ε` for `t ≥ 0`. -/
theorem VerifiedSOSLyapunov.sq_le (W : VerifiedSOSLyapunov) {x : ℝ → Fin W.n → ℝ}
    (hx : ∀ t, HasDerivAt x (fun j => ev (W.f j) (env (x t))) t) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin W.n) :
    x t i ^ 2 ≤ Real.exp (-(2 * W.cert.alpha) * t) * ev W.cert.V (env (x 0)) / W.cert.eps :=
  (SOSLyapunovCertQ.valid_iff.1 W.valid).sq_le hx ht i

/-- When `α > 0`, every such motion goes to `0`. -/
theorem VerifiedSOSLyapunov.tendsto_zero (W : VerifiedSOSLyapunov) (ha : 0 < W.cert.alpha)
    {x : ℝ → Fin W.n → ℝ} (hx : ∀ t, HasDerivAt x (fun j => ev (W.f j) (env (x t))) t)
    (i : Fin W.n) : Filter.Tendsto (fun t => x t i) Filter.atTop (nhds 0) :=
  (SOSLyapunovCertQ.valid_iff.1 W.valid).tendsto_zero ha hx i

/-- Every motion `ẋ(t) = f(x(t))` (defined for every `t`) that starts with `V(x(0)) < c`
obeys `x(t)ᵢ² ≤ e^{−2αt} V(x(0)) / ε` for `t ≥ 0`. Nothing is claimed for other starts. -/
theorem VerifiedSOSRegion.sq_le (W : VerifiedSOSRegion) {x : ℝ → Fin W.n → ℝ}
    (hx : ∀ t, HasDerivAt x (fun j => ev (W.f j) (env (x t))) t)
    (h0 : ev W.cert.V (env (x 0)) < W.cert.level) {t : ℝ} (ht : 0 ≤ t) (i : Fin W.n) :
    x t i ^ 2 ≤ Real.exp (-(2 * W.cert.alpha) * t) * ev W.cert.V (env (x 0)) / W.cert.eps :=
  (SOSRegionCertQ.valid_iff.1 W.valid).sq_le hx h0 ht i

/-- When `α > 0`, every such motion goes to `0`. -/
theorem VerifiedSOSRegion.tendsto_zero (W : VerifiedSOSRegion) (ha : 0 < W.cert.alpha)
    {x : ℝ → Fin W.n → ℝ} (hx : ∀ t, HasDerivAt x (fun j => ev (W.f j) (env (x t))) t)
    (h0 : ev W.cert.V (env (x 0)) < W.cert.level) (i : Fin W.n) :
    Filter.Tendsto (fun t => x t i) Filter.atTop (nhds 0) :=
  (SOSRegionCertQ.valid_iff.1 W.valid).tendsto_zero ha hx h0 i

end Englib.Cert
