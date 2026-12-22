/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Reliability.Hierarchy.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith

/-!
# Capacity design: a hierarchy of strengths

Capacity design chooses which part of a system gives way first, and makes everything else strong
enough for what that part can deliver. In a frame, beam ends form plastic hinges and the shear
of the beams, the columns, the joints and the foundations are made stronger than the forces the
hinges can carry; in a braced frame, the braces yield and their connections must not break; in a
bolted joint, the plate yields before the bolts shear; in an electrical installation, the fuse
nearest a fault blows before those upstream; a shear pin breaks before the gearbox.

Here a **fuse** carries a force between its strengths, raised by an overstrength factor (the
spread of material strength and hardening); a **protected part** has a demand that is linear in
the fuse forces (from the equilibrium of a free body or a code's formula), plus actions the fuses
do not limit, and strengths it must stay within. The check takes, for each part, the worst
combination of fuse forces, each at either end of its range.

## Main definitions

* `Hierarchy.Fuse`, `Hierarchy.Part`, `Hierarchy.Design`; `Design.Within`: fuse forces within
  the overstrength (in `Defs`).
* `Design.upper`, `Design.lower`: the extreme demands on a part; the check `Design.okB` (in
  `Defs`).

## Main statements

* `Hierarchy.Design.within_parts`: **if the check passes, every protected part holds whatever
  the fuses carry, up to their overstrength**: whichever way the fuses share the load, none of
  them can deliver enough to fail a protected part.
* `Hierarchy.Design.fuses_reach`: the fuses can all reach their strength at once with every
  protected part holding, so the fuses, not the protected parts, limit the system.

## Implementation notes

A claim about the free bodies, factors and strengths given: which free bodies and factors a
design must use (the overstrength factor, a resistance factor, the ratio of column to beam
strength) is the code's, cited by issuer, edition and clause; that the overstrength factor covers
the real strength of the fuses is evidence. That the real system forms the intended mechanism
(higher modes, strain hardening, the loading path, dynamics) is not proved here. A fuse listed
twice in a part only makes the check more cautious.

## Tags

capacity design, strength hierarchy, overstrength, ductility, fuse, selectivity, plastic hinge

## Summary

- Contents: capacity design, a hierarchy of strengths: fuses with an overstrength, and the parts
  they protect
- Results: a checked design **keeps every protected part within its strength whatever the fuses
  carry up to their overstrength**; the fuses can all reach their strength first
-/

@[expose] public section

namespace Englib

namespace Hierarchy

namespace Design

variable {f : Nat} (D : Design f)

/-- One term is at most its largest value over the fuse's range. -/
theorem term_le {x : Fin f → ℚ} (hx : D.Within x) (t : Fin f × ℚ) :
    t.2 * x t.1 ≤
      if 0 ≤ t.2 then t.2 * (D.fuses t.1).top else t.2 * (D.fuses t.1).bot := by
  obtain ⟨hb, ht⟩ := hx t.1
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left ht h
  · exact mul_le_mul_of_nonpos_left hb (le_of_lt (not_le.mp h))

/-- One term is at least its smallest value over the fuse's range. -/
theorem le_term {x : Fin f → ℚ} (hx : D.Within x) (t : Fin f × ℚ) :
    (if 0 ≤ t.2 then t.2 * (D.fuses t.1).bot else t.2 * (D.fuses t.1).top) ≤
      t.2 * x t.1 := by
  obtain ⟨hb, ht⟩ := hx t.1
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left hb h
  · exact mul_le_mul_of_nonpos_left ht (le_of_lt (not_le.mp h))

/-- **The demand on a part lies between `lower` and `upper`** whenever the fuses are within
their overstrength. -/
theorem demand_mem {x : Fin f → ℚ} (hx : D.Within x) (P : Part f) :
    D.lower P ≤ P.demand x ∧ P.demand x ≤ D.upper P := by
  refine ⟨add_le_add_right (List.sum_le_sum fun t _ => ?_) _,
    add_le_add_right (List.sum_le_sum fun t _ => ?_) _⟩
  · exact D.le_term hx t
  · exact D.term_le hx t

/-- **Every protected part holds whatever the fuses carry, up to their overstrength**, when the
check passes. -/
theorem within_parts (h : D.okB = true) {x : Fin f → ℚ} (hx : D.Within x) :
    ∀ P ∈ D.parts, P.lo ≤ P.demand x ∧ P.demand x ≤ P.hi := by
  simp only [okB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  intro P hP
  obtain ⟨hl, hu⟩ := h.2 P hP
  obtain ⟨h1, h2⟩ := D.demand_mem hx P
  exact ⟨le_trans hl h1, le_trans h2 hu⟩

/-- The fuses are well formed when the check passes. -/
theorem wellFormed (h : D.okB = true) (k : Fin f) : (D.fuses k).WellFormed := by
  simp only [okB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at h
  exact h.1 k

/-- **The fuses can all reach their strength first**: with every fuse at its strength `hi`
(or any forces between its strengths `lo` and `hi`), the forces are within the overstrength, so
every protected part holds. -/
theorem fuses_reach (h : D.okB = true) {x : Fin f → ℚ}
    (hx : ∀ k, (D.fuses k).lo ≤ x k ∧ x k ≤ (D.fuses k).hi) :
    ∀ P ∈ D.parts, P.lo ≤ P.demand x ∧ P.demand x ≤ P.hi := by
  refine D.within_parts h fun k => ?_
  obtain ⟨hlo, hhi, hov⟩ := D.wellFormed h k
  obtain ⟨h1, h2⟩ := hx k
  simp only [Fuse.top, Fuse.bot]
  constructor
  · nlinarith
  · nlinarith

end Design

end Hierarchy

end Englib
