/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.OtherEngineering.InstrumentLag
public import Englib.Core.Elementary.Exp
public import Englib.OtherEngineering.Instrument

/-!
# Instrument lag certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedInstrumentLag.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **Every lagging reading is within the tolerance** after the wait and at every later time. -/
theorem VerifiedInstrumentLag.within (V : VerifiedInstrumentLag) {x : ℝ} {y : ℝ → ℝ}
    (hy : Instrument.IsLagging V.tau x y) (h0 : |y 0 - x| ≤ V.e0) {s : ℝ} (hs : (V.t : ℝ) ≤ s) :
    |y s - x| ≤ V.tol := by
  have h_V_ok := V.ok
  simp only [InstrumentLagCheck, Englib.ExpBounds.expHiQ_eq] at h_V_ok
  obtain ⟨hτ, ht, he, hc⟩ := h_V_ok
  have hτ' : (0 : ℝ) < V.tau := by exact_mod_cast hτ
  have he' : (0 : ℝ) ≤ V.e0 := by exact_mod_cast he
  have e1 := ExpBounds.le_expHi (-(V.t / V.tau))
  have hc' : ((V.e0 * ExpBounds.expHi (-(V.t / V.tau)) : ℚ) : ℝ) ≤ (V.tol : ℝ) := by
    exact_mod_cast hc
  push_cast at e1 hc'
  rw [hy.eq hτ'.ne' s, add_sub_cancel_left, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hmono : Real.exp (-(s / V.tau)) ≤ Real.exp (-(V.t / V.tau)) :=
    Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right hs hτ'.le))
  calc |y 0 - x| * Real.exp (-(s / V.tau)) ≤ V.e0 * Real.exp (-(V.t / V.tau)) :=
        mul_le_mul h0 hmono (Real.exp_pos _).le he'
    _ ≤ V.e0 * ExpBounds.expHi (-(V.t / V.tau)) := mul_le_mul_of_nonneg_left e1 he'
    _ ≤ V.tol := hc'

end Englib.Cert
