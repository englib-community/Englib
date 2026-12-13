/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Grids, springs, joints, controllers, chemistry

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

/-! ## Grids, springs, joints, controllers, chemistry -/

/-- One line and a load: accepted; refused when its limit is too low. -/
example :
    let c (limit : ℚ) : ACGrid.Case 2 :=
      ⟨⟨⟨[⟨0, 1, by decide⟩]⟩, fun _ => 0, fun _ => 1 / 10⟩, ⟨![1, 1], ![0, -1 / 10]⟩,
        ![0, -1], ![0, 1 / 10], ![true, false], 1 / 10, 9 / 10, 11 / 10, fun _ => limit⟩
    (c 2).Check ∧ ¬ (c (1 / 2)).Check := by
  decide +kernel

/-- Spring: accepted; refused with a thin wire. -/
example :
    let c (wire : ℚ) : Spring.Design := ⟨200, 30, wire, 8, 80000, 6 / 5, 400, 30⟩
    (c 4).Check ∧ ¬ (c 3).Check := by
  decide +kernel

/-- Two bolts: accepted; refused with a larger moment. -/
example :
    let c (m : ℚ) : Group.Joint 2 ℚ := ⟨![1, 1], ![-1, 1], ![0, 0], 2, 0, m⟩
    (c 2).Check 2 ∧ ¬ (c 4).Check 2 := by
  decide +kernel

/-- Controller: accepted; refused when it adds up the error too fast. -/
example :
    let c (ki : ℚ) : PID.Loop := ⟨1, 2, 1 / 2, 2, 20, ki, 5⟩
    (c 10).Check ∧ ¬ (c 100).Check := by
  decide +kernel

/-- `A = B` with constant 1 stops halfway: accepted; refused with a bracket that misses it. -/
example :
    let c (hi : ℚ) : Equilibrium.Bracket 2 := ⟨![1, 0], ![1, 0], ![0, 1], 1, 2 / 5, hi⟩
    (c (3 / 5)).Check ∧ ¬ (c (9 / 20)).Check := by
  decide +kernel

/-- Column: accepted; refused with fewer stages. -/
example :
    let c (stages : ℕ) : Distillation.Column :=
      ⟨⟨5 / 2, 2, 1 / 2, 95 / 100, 1 / 2, 5⟩, stages⟩
    (c 11).Check ∧ ¬ (c 8).Check := by
  decide +kernel
