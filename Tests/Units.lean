/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Units

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-! ## Units -/

/-- Hooke's law with exact integers: 2 N/m × 3 m = 6 N. -/
example : (hooke (⟨2⟩ : Stiffness Int) (⟨3⟩ : Length Int)).val = 6 := rfl

example : Dim.force ≠ Dim.length := by decide

/-- Adding a length to a force is rejected by the elaborator. -/
example : True := by
  fail_if_success
    have := (⟨1⟩ : Length Int) + (⟨1⟩ : Force Int)
  trivial

end Englib.Tests
