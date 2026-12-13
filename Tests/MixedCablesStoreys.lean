/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Cables, storeys, electronics, queues, quality, doses

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

/-! ## Cables, storeys, electronics, queues, quality, doses -/

/-- Cable: accepted; refused when too weak. -/
example :
    let c (strength : ℚ) : Cable.Design := ⟨100, 10, 2000, strength, 7⟩
    (c 2200).Check ∧ ¬ (c 2000).Check := by
  decide +kernel

/-- Two floors: accepted; refused when the lower storey is too soft. -/
example :
    let b (k : ℚ) : Seismic.Building :=
      ⟨2, fun _ => 1, fun i => if i = 0 then k else 10, fun _ => 2, fun _ => 1 / 5⟩
    (b 10).Check ∧ ¬ (b 9).Check := by
  decide +kernel

/-- XOR in two ways: accepted; refused against a single NAND. -/
example :
    let x : Logic.Circuit := ⟨[(0, 1), (0, 2), (1, 2), (3, 4)], [5]⟩
    let y : Logic.Circuit := ⟨[(0, 0), (1, 1), (0, 3), (2, 1), (4, 5)], [6]⟩
    (⟨2, x, y⟩ : Logic.Pair).Check ∧ ¬ (⟨2, x, ⟨[(0, 1)], [2]⟩⟩ : Logic.Pair).Check := by
  decide +kernel

/-- Amplifier: accepted; refused when its own gain is too small. -/
example :
    let c (alone : ℚ) : Amplifier.Design := ⟨alone, 990, 1010, 8910, 9090, 97 / 10, 103 / 10⟩
    (c 100000).Check ∧ ¬ (c 50).Check := by
  decide +kernel

/-- Waiting line: accepted; refused with fewer places. -/
example :
    let c (places : ℕ) : Queue.Line := ⟨8, 10, places, 3 / 100⟩
    (c 10).Check ∧ ¬ (c 5).Check := by
  decide +kernel

/-- Sampling plan: accepted; refused when too many bad parts are allowed. -/
example :
    let c (allowed : ℕ) : Quality.Plan := ⟨10, allowed, 1 / 100, 1 / 20, 1 / 2, 1 / 10⟩
    (c 1).Check ∧ ¬ (c 4).Check := by
  decide +kernel

/-- Doses: accepted; refused when too large. -/
example :
    let c (dose : ℚ) : Dosing.Plan := ⟨dose, 2 / 5, 3 / 5, 3, 6, 25⟩
    (c 10).Check ∧ ¬ (c 12).Check := by
  decide +kernel
