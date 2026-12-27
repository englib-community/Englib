/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: formulas with corners, and where formulas are defined

`min`, `max` and `|a|` in formulas (`Englib.Core.Formula`), the cuts of a box on which a formula has
no range, and `Formula.Defined`.
-/

open Englib Englib.Formula

/-- Inputs `x` in `[−1, 2]`. -/
def cornerBox : Array (Interval ℚ) := #[⟨-1, 2⟩]

/-- The ends of a range. -/
def ends (I : Option (Interval ℚ)) : Option (ℚ × ℚ) := I.map fun I => (I.lo, I.hi)

/-! ### Ranges and slopes -/

#guard ends (encloseQ cornerBox (absOf (.var 0))) == some (0, 2)
#guard ends (encloseQ #[⟨-3, -1⟩] (absOf (.var 0))) == some (1, 3)
#guard ends (encloseQ cornerBox (minOf (.var 0) (.const 1))) == some (-1, 1)
#guard ends (encloseQ cornerBox (maxOf (.var 0) (.const 1))) == some (1, 2)
-- across the corner, the slope range spans both parts; on one side it is that of one part
#guard ends (slopeQ cornerBox 0 (absOf (.var 0))) == some (-1, 1)
#guard ends (slopeQ #[⟨-3, -1⟩] 0 (absOf (.var 0))) == some (-1, -1)
#guard ends (slopeQ #[⟨1, 3⟩] 0 (absOf (.var 0))) == some (1, 1)
#guard ends (slopeQ cornerBox 0 (minOf (.var 0) (.const 1))) == some (0, 1)
#guard ends (slopeQ #[⟨2, 3⟩] 0 (minOf (.var 0) (.const 1))) == some (0, 0)
#guard ends (slopeQ #[⟨2, 3⟩] 0 (maxOf (.var 0) (.const 1))) == some (1, 1)
-- no derivative formula at a corner
#guard (encloseQ cornerBox (diff 0 (absOf (.var 0)))).isNone

/-! ### Cutting where a formula has no range -/

/-- `√(x² − x + 1)`: defined everywhere, but `x² − x + 1` looks negative on `[−1, 2]`. -/
def cornerRoot : Formula :=
  .sqrt (.add (.sub (.pow (.var 0) 2) (.var 0)) (.const 1))

#guard (encloseQ cornerBox cornerRoot).isNone
#guard checkSplitMVQ cornerRoot (some 0) (some 2) 8 cornerBox
#guard checkPinnedQ cornerRoot (some 0) (some 2) 8 cornerBox
-- the input that matters is cut, not the widest one
#guard splitIndexQ (.add (.var 0) (.sqrt (.sub (.pow (.var 1) 2) (.sub (.var 1) (.const 1)))))
  #[⟨0, 1000000⟩, ⟨-1, 2⟩] = 1
-- `√x` on `[−1, 2]` has no value at `x = −1`, and no cut can hide it
#guard !checkSplitMVQ (.sqrt (.var 0)) (some 0) none 12 cornerBox
#guard !checkPinnedQ (.sqrt (.var 0)) (some 0) none 12 cornerBox
#guard !checkPinnedQ (.div (.const 1) (maxOf (.var 0) (.const 0))) (some 0) none 12 cornerBox
-- a curve table from −1 to 1 read up to 2, where the formula only rises: the low end alone is
-- inside the table
#guard !checkPinnedQ (.curve (.var 0) [(-1, 0, 1), (0, 1, 1), (1, 2, 1)]) (some (-1)) none 12
  cornerBox

/-! ### What the theorems give -/

/-- At every real `x` in `[−1, 2]` the square root is taken of a number that is not negative. -/
example {x : ℕ → ℝ} (hx : InBox cornerBox x) (h : checkSplitMV cornerRoot (some 0) (some 2) 8
    cornerBox = true) : 0 ≤ x 0 ^ 2 - x 0 + 1 := by
  simpa [cornerRoot, Defined, eval] using (defined_of_checkSplitMV 8 h hx).2

/-- A division by 0 is not defined, although Lean gives it the value 0. -/
example (x : ℕ → ℝ) : ¬ Defined x (.div (.const 1) (.const 0)) := by simp [Defined, eval]

/-- `|a|` between two points: its slope is in the slope range, also across the corner. -/
example {x0 : ℕ → ℝ} {s t : ℝ} (hs : InBox cornerBox (Function.update x0 0 s))
    (ht : InBox cornerBox (Function.update x0 0 t)) {S : Interval ℚ}
    (hS : slope cornerBox 0 (absOf (.var 0)) = some S) :
    ∃ σ, Interval.Mem σ (toR S) ∧ |t| - |s| = σ * (t - s) := by
  simpa [eval] using slope_mem hs ht _ hS
