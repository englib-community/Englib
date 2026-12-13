/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Circuits

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

/-! ## Circuits -/

/-- A source of 3 V feeds resistances of 1 and 2 ohm: the current is 1 A, and not 2 A. -/
example :
    let C : Circuit 2 ℚ :=
      ⟨⟨[⟨0, 1, by decide⟩, ⟨1, 0, by decide⟩]⟩, ![1, 2], ![0, 0], ![3, 0], ![0, 0],
        ![0, 0], ![0, 0]⟩
    let s (i : ℚ) : C.State := ⟨![0, 2], ![0, 0], ![i, i], ![0, 0]⟩
    C.Solves (s 1) ∧ ¬ C.Solves (s 2) := by
  decide +kernel

/-- Alternating current: 5 V across the resistance 3 and the reactance 4 gives 1 A. -/
example :
    let C : Circuit 2 ℚ :=
      ⟨⟨[⟨0, 1, by decide⟩, ⟨1, 0, by decide⟩]⟩, ![3, 1], ![4, 0], ![4, 0], ![4, 0],
        ![0, 0], ![0, 0]⟩
    C.Solves ⟨![0, 1], ![0, 0], ![1, 1], ![0, 0]⟩ := by
  decide +kernel

/-- Charging a capacitor: after 9 time constants at most a tenth of the distance is left. -/
example {y : ℝ → ℝ} (h : Transient.FirstOrder 1 1 y) (h0 : y 0 = 0) : |y 9 - 1| ≤ 1 / 10 := by
  refine h.settled one_pos (by norm_num) ?_
  rw [h0]
  norm_num
