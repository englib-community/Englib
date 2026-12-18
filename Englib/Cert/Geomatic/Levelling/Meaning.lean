/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Geomatic.Levelling
public import Englib.Geomatic.Levelling
public import Englib.Core.Elementary.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Rat.BigOperators

/-!
# Levelling loop certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedLevelling.misclosure_le`.
* `Cert.VerifiedLevelling.adjusted_closes`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- The check, in the model's words. -/
theorem VerifiedLevelling.ok' (V : VerifiedLevelling) :
    (∀ i, 0 ≤ V.l i) ∧ 0 < ∑ i, V.l i ∧ 0 ≤ V.c ∧
      Levelling.misclosure V.d ^ 2 ≤ V.c ^ 2 * ∑ i, V.l i := by
  simpa only [LevellingCheck, Levelling.misclosureQ_eq, Fin.sum_ofFn] using V.ok

/-- **The misclosure is at most `c √L`.** -/
theorem VerifiedLevelling.misclosure_le (V : VerifiedLevelling) :
    |((Levelling.misclosure V.d : ℚ) : ℝ)| ≤ V.c * Real.sqrt (∑ i, (V.l i : ℝ)) := by
  obtain ⟨-, hL, hc, h⟩ := V.ok'
  have hc' : (0 : ℝ) ≤ V.c := by exact_mod_cast hc
  have hsum : ((∑ i, V.l i : ℚ) : ℝ) = ∑ i, (V.l i : ℝ) := Rat.cast_sum _ _
  have h' : ((Levelling.misclosure V.d : ℚ) : ℝ) ^ 2 ≤ (V.c : ℝ) ^ 2 * ∑ i, (V.l i : ℝ) := by
    rw [← hsum]; exact_mod_cast h
  have hL' : (0 : ℝ) ≤ ∑ i, (V.l i : ℝ) := by rw [← hsum]; exact_mod_cast hL.le
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hc', ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt h'

/-- **The steps corrected in proportion to the lengths close exactly.** -/
theorem VerifiedLevelling.adjusted_closes (V : VerifiedLevelling) :
    Levelling.misclosure (Levelling.adjusted V.d V.l) = 0 :=
  Levelling.adjusted_closes V.d V.l V.ok'.2.1.ne'

end Englib.Cert
