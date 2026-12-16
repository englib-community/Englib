/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Chemical.StepResponse
public import Englib.Core.Elementary.Exp
public import Englib.Chemical.FirstOrder

/-!
# First-order step response certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedStepResponse.share_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **At least the share claimed of the change is made**, at this time and every later one. -/
theorem VerifiedStepResponse.share_le (V : VerifiedStepResponse) {s : ℝ} (hs : (V.t : ℝ) ≤ s) :
    (V.p : ℝ) * (V.G * V.u) ≤ FirstOrder.step V.G V.u V.tau s := by
  have h_V_ok := V.ok
  simp only [StepResponseCheck, Englib.ExpBounds.expHiQ_eq] at h_V_ok
  obtain ⟨hGu, hτ, h⟩ := h_V_ok
  have hGu' : (0 : ℝ) ≤ V.G * V.u := by exact_mod_cast hGu
  have hτ' : (0 : ℝ) < V.tau := by exact_mod_cast hτ
  have e := ExpBounds.le_expHi (-(V.t / V.tau))
  have h' : ((V.p : ℚ) : ℝ) ≤ ((1 - ExpBounds.expHi (-(V.t / V.tau)) : ℚ) : ℝ) := by
    exact_mod_cast h
  push_cast at e h'
  have hp : (V.p : ℝ) ≤ 1 - Real.exp (-(V.t / V.tau)) := by linarith
  refine le_trans ?_ (FirstOrder.step_mono hGu' hτ' hs)
  unfold FirstOrder.step
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hp hGu'

end Englib.Cert
