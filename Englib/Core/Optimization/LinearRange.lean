/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Optimization.LinearRange.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Ring.Rat

/-!
# Ranges forced by linear limits, and mistakes that cannot hide

Unknowns are tied by limits `low ≤ a·x ≤ high`: a measure with its tolerance, a wall thickness that
is the same on both sides, a level. The range that another combination `c·x` can take is proved by
adding rows: with multipliers `y` such that `Σ yᵢ aᵢ = c`, `c·x = Σ yᵢ (aᵢ·x)` is at least the
sum of `yᵢ` times the limit on the side of the sign of `yᵢ`.

Take for `c` the expression of one measure, and rows other than its own: its true value is then
forced into a range `[L, U]` by the rest. A measure whose stated limits are `w` apart, centred on
a reading that is wrong by more than `(U − L) + w`, has limits that do not meet that range: such a
mistake cannot hide.

## Summary

- Contents: guaranteed ranges of a linear expression under linear limits with free unknowns
- Results: **the multipliers prove the range; a large enough mistake in one limit must conflict**

## Main definitions

* `LinearRange.value`, `LinearRange.Row`: expressions and limits.
* `LinearRange.atLeast`: the check of a lower bound by multipliers.

## Main statements

* `LinearRange.atLeast_sound`: **wherever the rows used are met, `c·x` is at least the bound**.
* `LinearRange.mistake_conflicts`: **a reading wrong by more than the width of the range and of its
  own limits has limits outside the range**.

## Implementation notes

The rows used are added up as a list of terms, sorted by unknown and summed run by run, so the
work grows as the number of terms times its logarithm. Multipliers are found outside; any
method of linear programming gives them.

## References

* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004 (weak
  duality of linear programs).

## Tags

linear programming, duality, measurement, tolerance, blunder detection, survey

## Field

- ANZSRC 2020: 490304 Optimisation
- MSC 2020: 90C05 Linear programming
-/

@[expose] public section

namespace Englib.LinearRange

variable (x : Nat → Rat)

lemma value_append (a b : Terms) : value x (a ++ b) = value x a + value x b := by
  induction a with
  | nil => simp [value]
  | cons t ts ih => simp only [List.cons_append, value, ih]; ring

lemma value_scale (y : Rat) (ts : Terms) :
    value x (ts.map fun t => (t.1, y * t.2)) = y * value x ts := by
  induction ts with
  | nil => simp [value]
  | cons t ts ih => simp only [List.map_cons, value, ih]; ring

lemma value_negate (c : Terms) : value x (negate c) = -value x c := by
  induction c with
  | nil => simp [negate, value]
  | cons t ts ih =>
    simp only [negate, List.map_cons, value] at ih ⊢
    rw [ih]; ring

lemma value_perm {a b : Terms} (h : a.Perm b) : value x a = value x b := by
  induction h with
  | nil => rfl
  | cons t _ ih => simp only [value, ih]
  | swap s t l => simp only [value]; ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma zeroRuns_sound (ts : Terms) (j : Nat) (s : Rat) (h : zeroRuns j s ts = true) :
    s * x j + value x ts = 0 := by
  induction ts generalizing j s with
  | nil =>
    simp only [zeroRuns, beq_iff_eq] at h
    simp [h, value]
  | cons t ts ih =>
    rw [zeroRuns] at h
    split at h
    next hj =>
      have := ih _ _ h
      rw [value, hj]
      linear_combination this
    next =>
      rw [Bool.and_eq_true, beq_iff_eq] at h
      rw [value, ih _ _ h.2, h.1]; ring

/-- Terms that cancel have the value zero at every point. -/
theorem cancels_sound {ts : Terms} (h : cancels ts = true) : value x ts = 0 := by
  unfold cancels at h
  rw [← value_perm x (List.mergeSort_perm ts fun a b => decide (a.1 ≤ b.1))]
  split at h
  next e => rw [e]; rfl
  next t rest e =>
    rw [e, value]
    exact zeroRuns_sound x rest _ _ h

lemma Row.le_of_side {r : Row} {y b v : Rat} (hs : r.side y = some b) (hv : r.admits v = true) :
    y * b ≤ y * v := by
  unfold Row.side at hs
  unfold Row.admits at hv
  rw [Bool.and_eq_true] at hv
  split at hs
  next hy =>
    rw [hs] at hv
    exact mul_le_mul_of_nonneg_left (of_decide_eq_true hv.1) hy
  next hy =>
    rw [hs] at hv
    exact mul_le_mul_of_nonpos_left (of_decide_eq_true hv.2) (le_of_not_ge hy)

lemma combine_sound (rows : Array Row) (l : List (Nat × Rat)) (ts : Terms) (s : Rat)
    (h : combine rows l = some (ts, s))
    (hx : ∀ p ∈ l, ∀ r, rows[p.1]? = some r → r.admits (value x r.terms) = true) :
    s ≤ value x ts := by
  induction l generalizing ts s with
  | nil =>
    simp only [combine, Option.some.injEq, Prod.mk.injEq] at h
    simp [← h.1, ← h.2, value]
  | cons p l ih =>
    obtain ⟨i, y⟩ := p
    rw [combine] at h
    split at h
    next => simp at h
    next r hr =>
      split at h
      next b ts' s' hb hc =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, ← h.2, value_append, value_scale]
        refine add_le_add (Row.le_of_side hb (hx (i, y) List.mem_cons_self r hr)) ?_
        exact ih _ _ hc fun q hq => hx q (List.mem_cons_of_mem _ hq)
      next => simp at h

/-- **The multipliers prove the bound.** Wherever the rows that are used are met, the expression
`c` is at least `bound`. Rows that are not used play no part. -/
theorem atLeast_sound {rows : Array Row} {c : Terms} {l : List (Nat × Rat)} {bound : Rat}
    (h : atLeast rows c l bound = true)
    (hx : ∀ p ∈ l, ∀ r, rows[p.1]? = some r → r.admits (value x r.terms) = true) :
    bound ≤ value x c := by
  unfold atLeast at h
  split at h
  next ts s hc =>
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    have h0 := cancels_sound x h.1
    rw [value_append, value_negate] at h0
    have := combine_sound x rows l ts s hc hx
    linarith [h.2]
  next => simp at h

/-- **A large mistake cannot hide.** The true value `t` lies in `[L, U]`. A reading is wrong by `d`
and has in addition an error of at most half the width `w` of its limits. If `d` is larger than
`(U − L) + w` in size, no value within its limits lies in `[L, U]`. -/
theorem mistake_conflicts {L U t d e w v : Rat} (ht : L ≤ t ∧ t ≤ U) (he : |e| ≤ w / 2)
    (hd : U - L + w < |d|) (hv : |v - (t + d + e)| ≤ w / 2) : v < L ∨ U < v := by
  rw [abs_le] at he hv
  rcases lt_abs.mp hd with h | h
  · right; linarith [ht.1, ht.2]
  · left; linarith [ht.1, ht.2]

end Englib.LinearRange
