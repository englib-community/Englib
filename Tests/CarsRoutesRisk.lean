/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Cars, routes, risk

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

/-! ## Cars, routes, risk -/

/-- Car: accepted; refused when it is too fast. -/
example :
    let c (speed : ℚ) : Braking.Design := ⟨speed, 3 / 2, 5, 45⟩
    (c 14).Check ∧ ¬ (c 28).Check := by
  decide +kernel

/-- Route with a detour that is shorter: accepted; the direct link is refused. -/
example :
    let g : Routing.Network := ⟨[(0, 1, 4), (0, 2, 1), (2, 1, 2)]⟩
    let p : ℕ → ℚ := fun i => if i = 1 then 3 else if i = 2 then 1 else 0
    g.Check [(0, 2, 1), (2, 1, 2)] 0 1 p ∧ ¬ g.Check [(0, 1, 4)] 0 1 p := by
  decide +kernel

/-- Two pumps: accepted; refused when one alone causes the accident. -/
example :
    let c (causes : List (Finset (Fin 2))) : Risk.Study 2 :=
      ⟨![1 / 100, 1 / 100], causes, 1 / 10000⟩
    (c [{0, 1}]).Check ∧ ¬ (c [{0}, {1}]).Check := by
  decide +kernel

/-- Bill: accepted; refused with a smaller budget. -/
example :
    let c (budget : ℚ) : Quantities.Bill 2 := ⟨![120, 85 / 2], ![140, 1150], budget⟩
    (c 70000).Check ∧ ¬ (c 60000).Check := by
  decide +kernel

/-- The car slides before it tips, for exact numbers. -/
example : Cornering.Upright (10 : ℚ) 50 (3 / 2) (1 / 2) 20 :=
  Cornering.upright_of_grips (μ := 4 / 5) (by norm_num [Cornering.Grips]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
