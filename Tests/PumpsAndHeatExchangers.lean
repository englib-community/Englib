/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Pumps and heat exchangers

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

/-! ## Pumps and heat exchangers -/

/-- Invented heat exchanger: accepted in the tested range, refused outside it or for too much
heat. -/
example :
    let x : Thermal.Exchanger := ⟨.counter, 10, 8, 15, 90, 20⟩
    let tests : List Validity.Point := [[("hot", 60)], [("hot", 100)]]
    x.Check tests [("hot", 90)] 300 ∧ ¬ x.Check tests [("hot", 120)] 300 ∧
      ¬ x.Check tests [("hot", 90)] 450 := by
  decide +kernel

/-- The check is about temperatures that exist. -/
example (x : Thermal.Exchanger) (tests : List Validity.Point) (use : Validity.Point) (n : ℚ)
    (hc : x.Check tests use n) :
    ∃ h c : ℝ → ℝ, Thermal.Exchange x.arrangement x.hotFlow x.coldFlow x.conductance h c ∧
      (n : ℝ) ≤ x.hotFlow * (h 0 - h 1) := by
  have h2 : (0 : ℝ) < x.coldFlow := by exact_mod_cast hc.2.1.2.1
  have h3 : (0 : ℝ) < x.conductance := by exact_mod_cast hc.2.1.2.2.1
  obtain ⟨h, c, e, hh, hk⟩ :=
    Thermal.exists_exchange x.arrangement (H := x.hotFlow) h2 h3 x.hot x.cold
  exact ⟨h, c, e, Thermal.Exchanger.needed_le_heat hc le_rfl e hh hk⟩

/-- Invented pump: accepted in the tested range; refused outside it, with a weak motor, and with
too little suction head. -/
example :
    let p (motor required : ℚ) : Fluid.Pump :=
      ⟨10, 1, 0, 1, 2, 0, 5, 1, required, 0, 1, 1 / 2, motor, 1, 2⟩
    let tests : List Validity.Point := [[("flow", 1)], [("flow", 3)]]
    (p 36 1).Check tests [] ∧ ¬ (p 36 1).Check [[("flow", 1)], [("flow", 3 / 2)]] [] ∧
      ¬ (p 35 1).Check tests [] ∧ ¬ (p 36 2).Check tests [] := by
  decide +kernel
