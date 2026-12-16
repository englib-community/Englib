/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Building.Clash.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Clash detection in building models

BIM software checks that a duct does not run through a beam. A first test uses boxes aligned with
the
axes: two boxes clash when they overlap on all three axes.

## Main definitions

* `Clash.Box`: a box from its lowest and highest corners.
* `Clash.Overlap`: the decidable test.
* `Clash.Mem`: a point in a box.

## Main statements

* `Clash.not_overlap`: **boxes that fail the test share no point**.
* `Clash.overlap_common`: **boxes that pass it share a point**: the test is exact.

## Implementation notes

A box test finds candidates; the real shapes inside the boxes are checked after.

## Tags

BIM, clash detection, bounding box, building information modelling

## Summary

- Contents: clash detection in building models (BIM)
- Results: **two boxes share a point exactly when they overlap on every axis**

## Field

ANZSRC 2020 `330204`
-/

@[expose] public section

namespace Englib

namespace Clash

variable {K : Type} [LinearOrder K]

/-- The box test. -/
def Overlap (a b : Box K) : Prop := ∀ i, a.lo i ≤ b.hi i ∧ b.lo i ≤ a.hi i

/-- The checker's `OverlapQ` (over `ℚ`, in `Defs`) is `Overlap`. -/
theorem OverlapQ_eq (a b : Box ℚ) :
    OverlapQ a b = Overlap a b := rfl

instance (a b : Box K) : Decidable (Overlap a b) := by unfold Overlap; infer_instance

/-- A point in a box. -/
def Mem (p : Fin 3 → K) (a : Box K) : Prop := ∀ i, a.lo i ≤ p i ∧ p i ≤ a.hi i

/-- The checker's `MemQ` (over `ℚ`, in `Defs`) is `Mem`. -/
theorem MemQ_eq (p : Fin 3 → ℚ) (a : Box ℚ) :
    MemQ p a = Mem p a := rfl

/-- **Boxes that fail the test share no point.** -/
theorem not_overlap {a b : Box K} (h : ¬ Overlap a b) : ¬ ∃ p, Mem p a ∧ Mem p b := by
  rintro ⟨p, ha, hb⟩
  exact h fun i => ⟨(ha i).1.trans (hb i).2, (hb i).1.trans (ha i).2⟩

/-- **Boxes that pass the test share a point.** -/
theorem overlap_common {a b : Box K} (ha : ∀ i, a.lo i ≤ a.hi i) (hb : ∀ i, b.lo i ≤ b.hi i)
    (h : Overlap a b) : ∃ p, Mem p a ∧ Mem p b :=
  ⟨fun i => max (a.lo i) (b.lo i),
    fun i => ⟨le_max_left _ _, max_le (ha i) (h i).2⟩,
    fun i => ⟨le_max_right _ _, max_le (h i).1 (hb i)⟩⟩

end Clash

end Englib
