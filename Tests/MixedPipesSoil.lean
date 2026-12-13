/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Turbulent pipes, water in soil, lines

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

/-! ## Turbulent pipes, water in soil, lines -/

/-- Invented pipe: accepted in the tested range, refused outside it and for too much loss. -/
example :
    let p (speed allowed : ℚ) : Fluid.TurbulentPipe :=
      ⟨1 / 50, 100, 1, 1 / 1000, speed, 1 / 1000, 10, allowed⟩
    let tests : List Validity.Point :=
      [[("reynolds", 500), ("roughness", 1 / 1000)], [("reynolds", 3000), ("roughness", 1 / 100)]]
    (p 2 1).Check tests [] ∧ ¬ (p 4 10).Check tests [] ∧ ¬ (p 2 (1 / 10)).Check tests [] := by
  decide +kernel

/-- Two equal layers with permeabilities 1 and 3: 3/2 across and 2 along. -/
example : Geotech.acrossLayers ![(1 : ℚ), 3] ![1, 1] = 3 / 2 ∧
    Geotech.alongLayers ![(1 : ℚ), 3] ![1, 1] = 2 := by
  decide +kernel

/-- A line of resistance 1 and reactance 2, with 10 at the far end and the current 1. -/
example : PowerLine.IsFlow (1 : ℚ) 2 10 1 0 11 2 := ⟨by norm_num, by norm_num⟩
