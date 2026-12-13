/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Modal combination: exact bounds of the correlation

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

/-! ## Modal combination: exact bounds of the correlation -/

open ModalCombination in
/-- Two modes 5 % apart, 5 % damping: `ρ ≈ 0.807452` (Der Kiureghian 1981); the exact bounds
bracket it within `10⁻¹²`. -/
example : 8074520 / 10 ^ 7 ≤ rhoLo (1 / 20) (21 / 20) ∧
    rhoHi (1 / 20) (21 / 20) ≤ 8074521 / 10 ^ 7 ∧
    rhoHi (1 / 20) (21 / 20) - rhoLo (1 / 20) (21 / 20) ≤ 3 / 10 ^ 12 := by
  decide +kernel
