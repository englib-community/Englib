/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Cross-sections bounded by polygons

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

/-! ## Cross-sections bounded by polygons -/

open PolygonSection in
/-- A rectangle 4 wide and 6 high: area 24, `∫ (z − c_z)² = 4 · 6³ / 12 = 72`,
`∫ (y − c_y)² = 6 · 4³ / 12 = 32`. -/
example : (ringMoments ![((0 : ℚ), (0 : ℚ)), (4, 0), (4, 6), (0, 6)]).centroidal =
    ⟨24, 0, 0, 32, 72, 0⟩ := by
  decide +kernel

open PolygonSection in
/-- The rectangle is a simple ring; the same corners in a crossing order are not. -/
example : Simple ![((0 : ℚ), (0 : ℚ)), (4, 0), (4, 6), (0, 6)] ∧
    ¬ Simple ![((0 : ℚ), (0 : ℚ)), (4, 0), (0, 6), (4, 6)] := by
  decide +kernel
