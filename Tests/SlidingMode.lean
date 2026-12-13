/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Sliding mode

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-! ## Sliding mode -/

/-- `F = 2`, `η = 1/2`, `k = 5/2`, `φ = 1/10`, `λ = 20`, `s0 = 1`, `e0 = 1/20`: reaching by
`9/5`, peak `1/20`. -/
def stageDesign : SlidingMode.Design := ⟨2, 1/2, 5/2, 1/10, 20, 1, 1/20, 9/5, 1/20⟩

/-- Kernel-checked validity. -/
theorem stageDesign_valid : stageDesign.Valid := by decide +kernel

/-- A gain below `F + η` is refused. -/
example : ¬ ({ stageDesign with k := 12/5 } : SlidingMode.Design).Valid := by decide +kernel

/-- A reaching time below `(s0 − φ)/η` is refused. -/
example : ¬ ({ stageDesign with reach := 1 } : SlidingMode.Design).Valid := by decide +kernel

end Englib.Tests
