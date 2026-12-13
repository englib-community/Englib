/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Reactor physics

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-! ## Reactor physics -/

/-- Two unknowns: `k` is exactly `3/2`, and a rough importance brackets it. -/
example : Nuclear.ImportanceBound (ι := Fin 2) (fun i j => if i = j then (2 : ℚ) else 0)
    (fun i j => if i = j then 1 else 2) (fun _ => 1) (3 / 2) (3 / 2) := by
  decide +kernel

/-- One group of precursors: positive reactivity, growing power. -/
example (D : Nuclear.Delayed (Fin 1)) : 0 < D.inhour 1 :=
  (D.inhour_pos_iff fun i => by linarith [D.decay_pos i]).mpr one_pos

/-- 1200 °C, 10 % and 0.5 % pass the United States limits; 1205 °C does not. -/
example (p q : Prop) : ∀ R ∈ Nuclear.CoolingRegulation.find? "US" "10-cfr-50.46-v1",
    Nuclear.CoolingResult.Check ⟨1200, 1 / 10, 1 / 200, p, q⟩ R ∧
    ¬ Nuclear.CoolingResult.Check ⟨1205, 1 / 10, 1 / 200, p, q⟩ R := by
  simp [Nuclear.CoolingRegulation.find?, Nuclear.coolingRegulations, Nuclear.CoolingResult.Check,
    Nuclear.CoolingRegulation.Within, Nuclear.celsius, Country.unitedStates]
  norm_num

/-- Uncertainty `0.003` covers the worst bias of the published benchmarks. -/
example : Nuclear.worstBias Nuclear.fastBenchmarks ≤ 3 / 1000 := by
  rw [Nuclear.worstBias_fastBenchmarks]; norm_num

/-- The French design guide is a recommendation; the dose articles are binding. -/
example : (Nuclear.coreDesignRegulations.all fun R => R.voidRef.force == .recommendation) ∧
    (Nuclear.doseRegulations.all fun R => R.limits.all fun c => c.ref.force == .binding) := by
  decide +kernel

/-- Feedback with negative coefficients: one balanced power, at `P = 1`. -/
example (P : ℝ) :
    (⟨3, -1, -1, -1, id, id, id⟩ : Nuclear.Feedback).reactivity P < 0 ↔ 1 < P := by
  refine Nuclear.Feedback.reactivity_neg_iff _ (Nuclear.Feedback.reactivity_strictAnti _
    (by norm_num) (by norm_num) (by norm_num) strictMono_id monotone_id monotone_id) ?_
  norm_num [Nuclear.Feedback.reactivity]

/-- Fuel: stock 100, one per unit energy, conversion `1/2`, power 2: 50 units of time to 50. -/
example : (⟨100, 1, 1 / 2, 2⟩ : Nuclear.FuelUse ℚ).cycleLength 50 = 50 := by
  norm_num [Nuclear.FuelUse.cycleLength, Nuclear.FuelUse.netRate]

end Englib.Tests
