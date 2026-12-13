/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Range of validity, plant

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-! ## Range of validity, plant -/

/-- Tests at 2 and 5: 4 is in range, 6 is refused, and so is a missing parameter. -/
example : Validity.InHull [[("e", 2)], [("e", 5)]] [("e", 4)] ∧
    ¬ Validity.InHull [[("e", 2)], [("e", 5)]] [("e", 6)] ∧
    ¬ Validity.InHull [[("e", 2)], [("e", 5)]] [("f", 4)] ∧
    ¬ Validity.InHull [[("e", 2)], [("e", 5)]] [] := by
  decide +kernel

/-- Four trains of which two are needed survive a single failure; two of two do not. -/
example : Redundancy.SingleFailure (C := Fin 4) (Redundancy.atLeast 2) ∧
    ¬ Redundancy.SingleFailure (C := Fin 2) (Redundancy.atLeast 2) := by
  unfold Redundancy.SingleFailure
  rw [Redundancy.tolerates_atLeast_iff (by simp), Redundancy.tolerates_atLeast_iff (by simp)]
  simp

/-- A thick vessel is refused even at low stress. -/
example : (⟨1, 100, 5⟩ : Pressure.Vessel).Check 10 30 ∧
    ¬ (⟨1, 100, 50⟩ : Pressure.Vessel).Check 10 30 := by
  decide +kernel

/-- Invented store: 80 units at one unit per hour cover 72 hours, 70 do not. -/
example : (⟨80, 1⟩ : Nuclear.Store).Covers 72 ∧ ¬ (⟨70, 1⟩ : Nuclear.Store).Covers 72 := by
  decide +kernel

end Englib.Tests
