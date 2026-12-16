/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.FluidThermal.PoiseuilleFlow
public import Englib.Core.Elementary.Trig
public import Englib.FluidThermal.Fluid.Pipe

/-!
# Laminar pipe flow certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedPoiseuilleFlow.flow_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **Every laminar profile with these data carries at least the flow claimed.** -/
theorem VerifiedPoiseuilleFlow.flow_ge (V : VerifiedPoiseuilleFlow) {u : ℝ → ℝ}
    (h : Fluid.IsLaminar V.G V.mu V.R u) :
    (V.Qmin : ℝ) ≤ ∫ r in (0 : ℝ)..V.R, 2 * Real.pi * r * u r := by
  obtain ⟨hG, hμ, hle⟩ := V.ok
  have hG' : (0 : ℝ) ≤ V.G := by exact_mod_cast hG
  have hμ' : (0 : ℝ) < V.mu := by exact_mod_cast hμ
  have hpi := TrigBounds.piLo_lt
  have h2 : ((V.Qmin : ℚ) : ℝ) ≤ ((TrigBounds.piLo * V.G * V.R ^ 4 / (8 * V.mu) : ℚ) : ℝ) := by
    exact_mod_cast hle
  push_cast at h2
  have hR4 : (0 : ℝ) ≤ (V.R : ℝ) ^ 4 := by positivity
  have e : Real.pi * (V.G : ℝ) * V.R ^ 4 - TrigBounds.piLo * V.G * V.R ^ 4 =
      V.G * V.R ^ 4 * (Real.pi - TrigBounds.piLo) := by ring
  have hn : (0 : ℝ) ≤ V.G * V.R ^ 4 * (Real.pi - TrigBounds.piLo) :=
    mul_nonneg (mul_nonneg hG' hR4) (sub_nonneg.2 hpi.le)
  have key : (TrigBounds.piLo : ℝ) * V.G * V.R ^ 4 / (8 * V.mu) ≤
      Real.pi * V.G * V.R ^ 4 / (8 * V.mu) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [h.flow]
  linarith

end Englib.Cert
