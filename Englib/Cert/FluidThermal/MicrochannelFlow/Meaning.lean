/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.FluidThermal.MicrochannelFlow
public import Englib.Core.Elementary.Trig
public import Englib.FluidThermal.Fluid.Microchannel

/-!
# Microchannel flow certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedMicrochannelFlow.flow_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The channel passes at least the flow claimed.** -/
theorem VerifiedMicrochannelFlow.flow_ge (V : VerifiedMicrochannelFlow) :
    (V.Qmin : ℝ) ≤ Microchannel.flow V.dp (Microchannel.resistance V.mu V.L V.r) := by
  obtain ⟨hp, hμ, hL, hr, hle⟩ := V.ok
  have hp' : (0 : ℝ) ≤ V.dp := by exact_mod_cast hp
  have hμ' : (0 : ℝ) < V.mu := by exact_mod_cast hμ
  have hL' : (0 : ℝ) < V.L := by exact_mod_cast hL
  have hr' : (0 : ℝ) < V.r := by exact_mod_cast hr
  have hpi := TrigBounds.piLo_lt
  have h2 : ((V.Qmin : ℚ) : ℝ) ≤
      ((V.dp * TrigBounds.piLo * V.r ^ 4 / (8 * V.mu * V.L) : ℚ) : ℝ) := by
    exact_mod_cast hle
  push_cast at h2
  have hr4 : (0 : ℝ) ≤ (V.r : ℝ) ^ 4 := by positivity
  have e : (V.dp : ℝ) * (Real.pi * V.r ^ 4) - V.dp * TrigBounds.piLo * V.r ^ 4 =
      V.dp * V.r ^ 4 * (Real.pi - TrigBounds.piLo) := by ring
  have hn : (0 : ℝ) ≤ V.dp * V.r ^ 4 * (Real.pi - TrigBounds.piLo) :=
    mul_nonneg (mul_nonneg hp' hr4) (sub_nonneg.2 hpi.le)
  have hd : (0 : ℝ) < 8 * V.mu * V.L := by positivity
  have key : (V.dp : ℝ) * TrigBounds.piLo * V.r ^ 4 / (8 * V.mu * V.L) ≤
      V.dp * (Real.pi * V.r ^ 4) / (8 * V.mu * V.L) :=
    div_le_div_of_nonneg_right (by linarith) hd.le
  have hres : Microchannel.flow V.dp (Microchannel.resistance V.mu V.L V.r) =
      V.dp * (Real.pi * V.r ^ 4) / (8 * V.mu * V.L) := by
    unfold Microchannel.flow Microchannel.resistance
    rw [div_div_eq_mul_div]
  rw [hres]
  linarith

end Englib.Cert
