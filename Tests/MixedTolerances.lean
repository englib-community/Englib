/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Tolerances, concrete, planning, barges

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

/-! ## Tolerances, concrete, planning, barges -/

/-- Two parts: accepted; refused with twice the tolerance. -/
example :
    let c (t : ℚ) : Uncertainty.Stack 2 := ⟨![1, -1], ![10, 9], ![t, t], 1 / 2, 3 / 2⟩
    (c (1 / 4)).Check ∧ ¬ (c (1 / 2)).Check := by
  decide +kernel

/-- Concrete: accepted; refused when there is so much steel that the concrete fails first. -/
example :
    let c (steel : ℚ) : Concrete.Section :=
      ⟨300, 500, steel, 435, 200000, 20, 4 / 5, 7 / 2000, 200000000⟩
    (c 1200).Check ∧ ¬ (c 5000).Check := by
  decide +kernel

/-- Plan of two tasks in a row: accepted; refused when they overlap. -/
example :
    let p : Industrial.Project 2 := ⟨![2, 3], [(0, 1)]⟩
    p.Check ![0, 2] 5 [0, 1] ∧ ¬ p.Check ![0, 1] 4 [0, 1] := by
  decide +kernel

/-- Barge: accepted; refused when its load is too high. -/
example :
    let b (centre : ℚ) : Floating.Barge := ⟨20, 10, 3, 400000, centre, 1000, 1 / 5, 1⟩
    (b 2).Check ∧ ¬ (b 5).Check := by
  decide +kernel
