/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Strength, fatigue, cracks, soil, channels, reliability, loans

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

/-! ## Strength, fatigue, cracks, soil, channels, reliability, loans -/

/-- Invented fatigue curve: accepted in the tested range, refused outside it and for too much
damage. -/
example :
    let c : Fatigue.Curve := ⟨1000, 2⟩
    let tests : List Validity.Point := [[("stress", 1)], [("stress", 10)]]
    Fatigue.Check c tests [] [(5, 20), (2, 100)] 1 ∧ ¬ Fatigue.Check c tests [] [(11, 1)] 1 ∧
      ¬ Fatigue.Check c tests [] [(5, 20), (2, 100)] (8 / 10) := by
  decide +kernel

/-- Invented crack: 10 is enough toughness, 5 is not. -/
example : (⟨1, 100, 1 / 400, 10⟩ : Fracture.Crack).Check ∧
    ¬ (⟨1, 100, 1 / 400, 5⟩ : Fracture.Crack).Check := by
  decide +kernel

/-- Invented wall: a light one slides. -/
example : (⟨1 / 3, 18, 4, 200, 1, 1 / 2, 3 / 2⟩ : Geotech.Wall).Check ∧
    ¬ (⟨1 / 3, 18, 4, 100, 1, 1 / 2, 3 / 2⟩ : Geotech.Wall).Check := by
  decide +kernel

/-- A hydraulic jump from depth 1 to depth 2: the critical depth cubed is 3. -/
example : OpenChannel.energy (2 : ℚ) 2 = 3 ∧ (1 : ℚ) ^ 2 / 2 + 3 / 1 = 2 ^ 2 / 2 + 3 / 2 := by
  decide +kernel

/-- Voting with bad parts is worse than one part. -/
example : Reliability.twoOfThree (4 / 10 : ℚ) < 4 / 10 ∧
    9 / 10 < Reliability.twoOfThree (9 / 10 : ℚ) := by
  decide +kernel

/-- A loan of 100 at 10 % is repaid by two payments of 1210 / 21. -/
example : Loan.payment (100 : ℚ) (1 / 10) 2 = 1210 / 21 ∧
    Loan.balance (100 : ℚ) (1 / 10) (1210 / 21) 2 = 0 := by
  decide +kernel

/-- An ideal turbine exists: wind 3, rotor 2, behind 1, at the Betz limit. -/
example : ∃ w : Wind.Turbine ℚ, w.power = 16 / 27 * (w.density * w.area * w.before ^ 3 / 2) :=
  ⟨⟨1, 1, 3, 2, 1, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩, by norm_num⟩
