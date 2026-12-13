/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: Drift, footings, heating, separation, storage

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

/-! ## Drift, footings, heating, separation, storage -/

/-- A shrinking state is accepted; a growing one is refused. -/
example :
    let c (a : ℚ) : Drift.Loop 1 :=
      ⟨fun _ _ => a, fun _ _ => 1 / 10, ![1 / 4], ![1], ![1], ![1]⟩
    (c (1 / 2)).Check ∧ ¬ (c 1).Check := by
  decide +kernel

/-- Footing: accepted; refused for a load that lifts one side. -/
example :
    let f (moment : ℚ) : Geotech.Footing 1 := ⟨2, 2, 600, moment, 250, ![2], ![20000], 1 / 10⟩
    (f 50).Check ∧ ¬ (f 250).Check := by
  decide +kernel

/-- Heating: accepted; refused when too weak. -/
example :
    let h (heating : ℚ) : Building.House :=
      ⟨20, 0, [⟨10, 1 / 10, 1 / 10, [(1 / 10, 1 / 10)]⟩], 1, heating, 15⟩
    (h 200).Check ∧ ¬ (h 100).Check := by
  decide +kernel

/-- Equal parts of substances with numbers 2 and 1/2: half becomes vapour. -/
example :
    let c (lo hi : ℚ) : Flash.Feed 2 := ⟨![1 / 2, 1 / 2], ![2, 1 / 2], lo, hi⟩
    (c (1 / 2) (1 / 2)).Check ∧ ¬ (c (3 / 5) 1).Check := by
  decide +kernel

/-- Storage: accepted; refused when the battery starts too empty. -/
example :
    let p (start : ℚ) : Storage.Plant :=
      ⟨1 / 2, 1, start, 1, 10, 4, 4, 0, [⟨0, 1, 0, 0, 1⟩, ⟨3, 1, 0, 2, 0⟩]⟩
    (p 2).Check ∧ ¬ (p 1).Check := by
  decide +kernel
