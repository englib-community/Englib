/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Static equilibrium of wrenches

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-! ## Static equilibrium of wrenches -/

/-- A column under a horizontal and a vertical load at its top (3 units high)
and its base reaction (force and moment). -/
def columnWrenches : Fin 2 → Wrench ℚ :=
  ![⟨![0, 0, 3], ![1, 0, -5], 0⟩, ⟨0, ![-1, 0, 5], ![0, -3, 0]⟩]

theorem column_balanced : Balanced 0 0 columnWrenches := by decide +kernel

/-- Hence the moment about the top of the column (or any point) vanishes. -/
example : momentAbout ![0, 0, 3] columnWrenches = 0 := column_balanced.momentAbout_eq_zero _

end Englib.Tests
