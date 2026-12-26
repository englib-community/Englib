/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.RankTree.Defs
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Tactic.Linarith

/-!
# Rank of each new item among the earlier ones

The search tree of `Englib.Core.RankTree.Defs` answers correctly: the rank it gives to a new
item is the number of items already seen that are below it, and it says that the item is already
there exactly when it is. This is what a program needs to rank each item of a long log among
those before it without comparing all pairs.

## Main definitions

* `RankTree.Holds lt T l`: the tree `T` is well formed and holds exactly the items of `l`.

## Main statements

* `RankTree.holds_nil`, `RankTree.Holds.insert`: the empty tree holds nothing, and adding a new
  item keeps the tree right.
* `RankTree.Holds.rank?_eq`: **the rank of `x` is the number of items below it, and there is no
  rank exactly when `x` is already in the tree**.

## Implementation notes

Nothing is proved about the depth of the tree, so about the speed.

## Tags

rank, order statistic, search tree, weight-balanced tree

## Summary

- Contents: a search tree that counts its items, for ranking each item of a log among the
  earlier ones
- Results: **the rank given is the number of earlier items below, and an item already present is
  always reported**
-/

@[expose] public section

namespace Englib

namespace RankTree

variable {α : Type*}

/-- Every node records the right number of items. -/
def Sized : RankTree α → Prop
  | nil => True
  | node s l _ r => s = l.toList.length + r.toList.length + 1 ∧ l.Sized ∧ r.Sized

theorem sized_nil : (nil : RankTree α).Sized := trivial

theorem Sized.size_eq {T : RankTree α} (h : T.Sized) : T.size = T.toList.length := by
  cases T with
  | nil => rfl
  | node s l a r => simp only [size, toList, h.1, List.length_append, List.length_cons]; omega

theorem Sized.mk {l r : RankTree α} (hl : l.Sized) (hr : r.Sized) (a : α) :
    (mk l a r).Sized := by
  simp only [RankTree.mk, Sized, hl.size_eq, hr.size_eq, hl, hr, and_self]

@[simp] theorem toList_mk (l : RankTree α) (a : α) (r : RankTree α) :
    (mk l a r).toList = l.toList ++ a :: r.toList := rfl

theorem toList_rotateLeft (l : RankTree α) (a : α) (r : RankTree α) :
    (rotateLeft l a r).toList = l.toList ++ a :: r.toList := by
  unfold rotateLeft
  split
  · rfl
  · simp [toList]
  · split <;> simp [toList]

theorem toList_rotateRight (l : RankTree α) (a : α) (r : RankTree α) :
    (rotateRight a r l).toList = l.toList ++ a :: r.toList := by
  unfold rotateRight
  split
  · rfl
  · simp [toList]
  · split <;> simp [toList]

/-- Rebalancing does not change the items or their order. -/
theorem toList_balance (l : RankTree α) (a : α) (r : RankTree α) :
    (balance l a r).toList = l.toList ++ a :: r.toList := by
  unfold balance
  split
  · rfl
  split
  · exact toList_rotateLeft l a r
  split
  · exact toList_rotateRight l a r
  · rfl

theorem sized_rotateLeft {l r : RankTree α} (hl : l.Sized) (a : α) (hr : r.Sized) :
    (rotateLeft l a r).Sized := by
  unfold rotateLeft
  split
  · exact hl.mk hr a
  · exact (hl.mk sized_nil a).mk hr.2.2 _
  · split
    · exact (hl.mk hr.2.1 a).mk hr.2.2 _
    · exact (hl.mk hr.2.1.2.1 a).mk (hr.2.1.2.2.mk hr.2.2 _) _

theorem sized_rotateRight {l r : RankTree α} (hl : l.Sized) (a : α) (hr : r.Sized) :
    (rotateRight a r l).Sized := by
  unfold rotateRight
  split
  · exact hl.mk hr a
  · exact hl.2.1.mk (Sized.mk sized_nil hr a) _
  · split
    · exact hl.2.1.mk (hl.2.2.mk hr a) _
    · exact (hl.2.1.mk hl.2.2.2.1 _).mk (hl.2.2.2.2.mk hr a) _

theorem sized_balance {l r : RankTree α} (hl : l.Sized) (a : α) (hr : r.Sized) :
    (balance l a r).Sized := by
  unfold balance
  split
  · exact hl.mk hr a
  split
  · exact sized_rotateLeft hl a hr
  split
  · exact sized_rotateRight hl a hr
  · exact hl.mk hr a

theorem sized_insert (lt : α → α → Bool) (x : α) {T : RankTree α} (h : T.Sized) :
    (T.insert lt x).Sized := by
  induction T with
  | nil => exact Sized.mk sized_nil sized_nil x
  | node s l a r hl hr =>
    unfold insert
    split
    · exact sized_balance (hl h.2.1) a h.2.2
    · exact sized_balance h.2.1 a (hr h.2.2)

/-- Adding an item adds it to the items, whatever the order. -/
theorem toList_insert_perm (lt : α → α → Bool) (x : α) (T : RankTree α) :
    (T.insert lt x).toList.Perm (x :: T.toList) := by
  induction T with
  | nil => exact List.Perm.refl _
  | node s l a r hl hr =>
    unfold insert
    split
    · rw [toList_balance]
      exact hl.append_right _
    · rw [toList_balance]
      refine ((hr.cons a).append_left _).trans ?_
      refine ((List.Perm.swap x a _).append_left _).trans ?_
      exact List.perm_middle

/-- The tree `T` is well formed (its items in increasing order, its counts right) and holds
exactly the items of `l`. -/
structure Holds [LinearOrder α] (T : RankTree α) (l : List α) : Prop where
  /-- The counts are right. -/
  sized : T.Sized
  /-- The items are in increasing order, without repetition. -/
  sorted : T.toList.Pairwise (· < ·)
  /-- They are the items of `l`. -/
  perm : T.toList.Perm l

variable [LinearOrder α] {lt : α → α → Bool}

/-- The empty tree holds no item. -/
theorem holds_nil : (nil : RankTree α).Holds [] :=
  ⟨trivial, List.Pairwise.nil, List.Perm.refl _⟩

theorem sorted_insert (hlt : ∀ a b, lt a b = true ↔ a < b) {x : α} {T : RankTree α}
    (h : T.toList.Pairwise (· < ·)) (hx : x ∉ T.toList) :
    (T.insert lt x).toList.Pairwise (· < ·) := by
  induction T with
  | nil => simp [insert, toList, mk]
  | node s l a r hl hr =>
    simp only [toList, List.pairwise_append, List.pairwise_cons, List.mem_cons,
      forall_eq_or_imp] at h
    simp only [toList, List.mem_append, List.mem_cons, not_or] at hx
    obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h
    unfold insert
    split
    · rename_i hxa
      rw [hlt] at hxa
      rw [toList_balance]
      simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
      refine ⟨hl h1 hx.1, ⟨h2, h3⟩, fun y hy => ?_⟩
      rcases List.mem_cons.mp ((toList_insert_perm lt x l).mem_iff.mp hy) with rfl | hy
      · exact ⟨hxa, fun b hb => hxa.trans (h2 b hb)⟩
      · exact h4 y hy
    · rename_i hxa
      rw [hlt, not_lt] at hxa
      have hax : a < x := lt_of_le_of_ne hxa (Ne.symm hx.2.1)
      rw [toList_balance]
      simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
      refine ⟨h1, ⟨fun y hy => ?_, hr h3 hx.2.2⟩, fun y hy => ⟨(h4 y hy).1, fun b hb => ?_⟩⟩
      · rcases List.mem_cons.mp ((toList_insert_perm lt x r).mem_iff.mp hy) with rfl | hy
        · exact hax
        · exact h2 y hy
      · rcases List.mem_cons.mp ((toList_insert_perm lt x r).mem_iff.mp hb) with rfl | hb
        · exact (h4 y hy).1.trans hax
        · exact (h4 y hy).2 b hb

/-- **Adding a new item keeps the tree right.** -/
theorem Holds.insert (hlt : ∀ a b, lt a b = true ↔ a < b) {x : α} {T : RankTree α} {l : List α}
    (h : T.Holds l) (hx : x ∉ l) : (T.insert lt x).Holds (x :: l) :=
  ⟨sized_insert lt x h.sized, sorted_insert hlt h.sorted fun hm => hx (h.perm.mem_iff.mp hm),
    (toList_insert_perm lt x T).trans (h.perm.cons x)⟩

theorem rank?_eq_of_sorted (hlt : ∀ a b, lt a b = true ↔ a < b) (x : α) {T : RankTree α}
    (hs : T.Sized) (h : T.toList.Pairwise (· < ·)) :
    T.rank? lt x =
      if x ∈ T.toList then none else some (T.toList.countP fun y => decide (y < x)) := by
  induction T with
  | nil => simp [rank?, toList]
  | node s l a r hl hr =>
    simp only [toList, List.pairwise_append, List.pairwise_cons, List.mem_cons,
      forall_eq_or_imp] at h
    obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h
    simp only [rank?, toList, hlt, List.mem_append, List.mem_cons, List.countP_append,
      List.countP_cons, hl hs.2.1 h1, hr hs.2.2 h3, hs.2.1.size_eq]
    rcases lt_trichotomy x a with hxa | rfl | hax
    · have hxr : x ∉ r.toList := fun hm => absurd (h2 x hm) hxa.not_gt
      have hr0 : r.toList.countP (fun y => decide (y < x)) = 0 :=
        List.countP_eq_zero.mpr fun y hy => by simpa using (hxa.trans (h2 y hy)).le
      simp [hxa, hxa.ne, hxr, hr0, hxa.not_gt]
    · simp
    · have hxl : x ∉ l.toList := fun hm => absurd (h4 x hm).1 hax.not_gt
      have hl0 : l.toList.countP (fun y => decide (y < x)) = l.toList.length :=
        List.countP_eq_length.mpr fun y hy => by simpa using (h4 y hy).1.trans hax
      by_cases hxr : x ∈ r.toList
      · simp [hax, hax.not_gt, hxr]
      · simp only [hax, hax.not_gt, hax.ne', hxl, hxr, hl0, ite_true, ite_false, or_self,
          Option.map_some, decide_true]
        congr 1
        omega

/-- **The rank of `x` is the number of items below it, and there is none exactly when `x` is
already in the tree.** -/
theorem Holds.rank?_eq (hlt : ∀ a b, lt a b = true ↔ a < b) (x : α) {T : RankTree α}
    {l : List α} (h : T.Holds l) :
    T.rank? lt x = if x ∈ l then none else some (l.countP fun y => decide (y < x)) := by
  rw [rank?_eq_of_sorted hlt x h.sized h.sorted, h.perm.countP_eq]
  simp only [h.perm.mem_iff]

end RankTree

end Englib
