/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Reinforced concrete: axial force and moment from a plane of strain

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

/-! ## Reinforced concrete: axial force and moment from a plane of strain -/

open Concrete.Interaction in
/-- A section 300 wide and 500 deep, no bars, with the parabola-rectangle law (`f_c = 17`,
`ε_c = 2/1000`, `n = 2`): with `3.5/1000` at the top and the neutral axis at depth 200, the
concrete carries `17/21 · f_c · 300 · 200 = 5780000/7` (the classical factor `17/21`). -/
example : (Section.axial ⟨⟨17, 2 / 1000, 2⟩, ⟨400, 200000⟩, [⟨0, 500, 300⟩], []⟩
    (35 / 10000) (-(35 / 10000) / 200) : ℚ) = 5780000 / 7 := by
  decide +kernel
