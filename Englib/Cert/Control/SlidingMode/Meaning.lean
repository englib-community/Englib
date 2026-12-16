/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.SlidingMode
public import Englib.Control.SlidingMode

/-!
# Sliding-mode certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedSlidingMode.reach_le`.
* `Cert.VerifiedSlidingMode.error_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- For every model error `|d| ≤ F` and switching term with `s c ≥ k |s|` outside the layer, the
sliding variable is within the layer from `reach` on. -/
theorem VerifiedSlidingMode.reach_le (V : VerifiedSlidingMode) {s d c : ℝ → ℝ}
    (hs : ∀ τ, HasDerivAt s (d τ - c τ) τ) (hd : ∀ τ, |d τ| ≤ V.D.F)
    (hc : ∀ τ, (V.D.phi : ℝ) ≤ |s τ| → V.D.k * |s τ| ≤ s τ * c τ) (h0 : |s 0| ≤ V.D.s0)
    {t : ℝ} (ht : (V.D.reach : ℝ) ≤ t) : |s t| ≤ V.D.phi :=
  V.valid.reach_le hs hd hc h0 ht

end Englib.Cert

namespace Englib.Cert

/-- Under the same hypotheses, with `s = ė + λ e` and `|e(0)| ≤ e0`, `|e(t)| ≤ peak` for all
`t ≥ 0`. -/
theorem VerifiedSlidingMode.error_le (V : VerifiedSlidingMode) {s d c e : ℝ → ℝ}
    (hs : ∀ τ, HasDerivAt s (d τ - c τ) τ) (hd : ∀ τ, |d τ| ≤ V.D.F)
    (hc : ∀ τ, (V.D.phi : ℝ) ≤ |s τ| → V.D.k * |s τ| ≤ s τ * c τ) (h0 : |s 0| ≤ V.D.s0)
    (he : ∀ τ, HasDerivAt e (s τ - V.D.lam * e τ) τ) (he0 : |e 0| ≤ V.D.e0) {t : ℝ}
    (ht : 0 ≤ t) : |e t| ≤ V.D.peak :=
  V.valid.error_le hs hd hc h0 he he0 ht

end Englib.Cert
