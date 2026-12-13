/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Feedback linearization

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-! ## Feedback linearization -/

/-- `ẋ = x² + u` with `u = −x² + v`: in `z = x`, `ż = v` exactly. -/
def squareLin : LinearizingFeedback 1 1 1 where
  f := fun _ => [(1, [2])]
  g := fun _ _ => [(1, [])]
  α := fun _ => [(-1, [2])]
  β := fun _ _ => [(1, [])]
  T := fun _ => [(1, [1])]
  A := 0
  B := 1

/-- Kernel-checked validity. -/
theorem squareLin_valid : squareLin.Valid := by decide +kernel

/-- Without the cancelling term, the identity fails. -/
example : ¬ ({ squareLin with α := fun _ => [] } : LinearizingFeedback 1 1 1).Valid := by
  decide +kernel

end Englib.Tests
