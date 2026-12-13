/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Nuclear engineering, regulations as data

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-! ## Nuclear engineering, regulations as data -/

/-- `k = 0.9`, one source neutron: never more than ten neutrons. -/
example (t : ℕ) : Nuclear.generation (9 / 10 : ℚ) 1 0 t ≤ 10 := by
  have h := Nuclear.generation_le (k := (9 / 10 : ℚ)) (s := 1) (n₀ := 0) (m := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl t
  norm_num at h ⊢
  exact h

/-- `k_eff = 0.93`, uncertainty `0.01`, margin `0.05` (invented): within it. -/
example (p : Prop) (k : ℝ) : (⟨93 / 100, 1 / 100, 1 / 20, p, k⟩ :
    Nuclear.Configuration).Below := by
  norm_num [Nuclear.Configuration.Below]

/-- `k_eff = 0.95` with the same uncertainty and margin is not. -/
example (p : Prop) (k : ℝ) : ¬ (⟨95 / 100, 1 / 100, 1 / 20, p, k⟩ :
    Nuclear.Configuration).Below := by
  norm_num [Nuclear.Configuration.Below]

/-- 20 mSv in each of two Januaries is within 20 mSv per twelve calendar months, not per
thirteen months. -/
example : Nuclear.MonthsOK 12 .calendarMonths 20 [20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20] ∧
    ¬ Nuclear.MonthsOK 12 .anyDay 20 [20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20] := by
  decide +kernel

/-- The country is a parameter: France has a regulation, Italy has none yet. -/
example : (Nuclear.DoseRegulation.find? "FR" "code-travail-dose-v1").isSome ∧
    Nuclear.DoseRegulation.find? "IT" "code-travail-dose-v1" = none ∧
    (Country.parse? "IT").isSome ∧ (Country.parse? "XX") = none := by
  decide +kernel

end Englib.Tests
