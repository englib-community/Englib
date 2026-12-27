/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Materials.Rainflow.Defs
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Tactic.Ring

/-!
# Rainflow counting of a load history

Which cycles does an irregular load history contain? The rainflow method pairs its turning points
into closed cycles. This file states the **four-point** form exactly and proves properties that
its users rely on.

## Main definitions

* `Rainflow.turning`: the values where the history changes direction, with its first and last
  value.
* `Rainflow.count`: the four-point count. While the step between two points is not larger than the
  step before and the step after, the two points form a closed cycle and are taken out.
* `Rainflow.closed`: a history that repeats, arranged to start and end at its greatest value.
* `Rainflow.cycles`: the full cycles, and the steps of the residue as half cycles.

## Main statements

* `Rainflow.count_perm`: **every turning point is counted exactly once**: the points of the closed
  cycles and those of the residue are, together, the turning points.
* `Rainflow.turning_changes`: between its neighbours, every turning point is a peak or a valley.
* `Rainflow.cycles_map`: **the count does not depend on the unit**: a history multiplied by a number
  above 0 has the same cycles, multiplied by it.

## Implementation notes

The condition is `X ≥ Y ≤ Z` with weak inequalities. The residue is counted by half cycles. For a
repeated history the residue of the arranged history is its largest cycle, as two halves.

## References

* S. Füser, *Graphical Rainflow Counting: Complete Algorithm for single courses (SCRF)*, HAW
  Hamburg, 2023, section 1 (four-point criterion, equation 2; residues; arrangement of a periodic
  signal), <https://oa.tib.eu/renate/bitstreams/c138dc60-2206-47b7-8035-311e2dbedf66/download>

## Tags

rainflow, cycle counting, fatigue, hysteresis loop, turning points, residue

## Summary

- Contents: the cycles of an irregular load history (four-point rainflow count)
- Results: **every turning point counted exactly once**; same count in every unit

## Field

ANZSRC 2020 `401699`
-/

@[expose] public section

namespace Englib

namespace Rainflow

universe u v

section Map

variable {α : Type u} {β : Type v} [LE α] [DecidableLE α] [DecidableEq α] [Sub α]
  [LE β] [DecidableLE β] [DecidableEq β] [Sub β]

/-- A function that keeps the order and the comparisons of distances: a change of unit. -/
structure Keeps (f : α → β) : Prop where
  /-- It keeps the order. -/
  le : ∀ x y, f x ≤ f y ↔ x ≤ y
  /-- Different values stay different. -/
  eq : ∀ x y, f x = f y ↔ x = y
  /-- It keeps the comparisons of distances. -/
  gap : ∀ a b c d, gap (f a) (f b) ≤ gap (f c) (f d) ↔ gap a b ≤ gap c d

variable {f : α → β}

theorem addPoint_map (h : Keeps f) (x : α) : ∀ s : List α,
    addPoint (f x) (s.map f) = (addPoint x s).map f
  | [] => rfl
  | [a] => by
    simp only [List.map_cons, List.map_nil, addPoint, h.eq]
    split <;> rfl
  | a :: b :: t => by
    simp only [List.map_cons, addPoint, h.eq, h.le]
    split
    · rfl
    · split <;> rfl

theorem turning_map (h : Keeps f) (l : List α) : turning (l.map f) = (turning l).map f := by
  have key : ∀ (l s : List α), (l.map f).foldl (fun s x => addPoint x s) (s.map f) =
      (l.foldl (fun s x => addPoint x s) s).map f := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons x l ih => intro s; rw [List.map_cons, List.foldl_cons, addPoint_map h, ih]; rfl
  rw [turning, turning, List.map_reverse, ← key]
  rfl

omit [DecidableEq α] [DecidableEq β] in
theorem feed_map (h : Keeps f) (d : α) : ∀ (s : List α) (out : List (α × α)),
    feed (f d) (s.map f) (out.map (Prod.map f f)) =
      ((feed d s out).1.map f, (feed d s out).2.map (Prod.map f f))
  | c :: b :: a :: t, out => by
    simp only [List.map_cons, feed, h.gap]
    split
    · exact feed_map h d (a :: t) ((b, c) :: out)
    · rfl
  | [], out => rfl
  | [c], out => rfl
  | [c, b], out => rfl

omit [DecidableEq α] [DecidableEq β] in
theorem count_map (h : Keeps f) (l : List α) :
    count (l.map f) = ((count l).1.map f, (count l).2.map (Prod.map f f)) := by
  have key : ∀ (l s : List α) (out : List (α × α)),
      (l.map f).foldl (fun r d => feed d r.1 r.2) (s.map f, out.map (Prod.map f f)) =
        ((l.foldl (fun r d => feed d r.1 r.2) (s, out)).1.map f,
          (l.foldl (fun r d => feed d r.1 r.2) (s, out)).2.map (Prod.map f f)) := by
    intro l
    induction l with
    | nil => intro s out; rfl
    | cons x l ih =>
      intro s out
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, feed_map h]
      exact ih _ _
  exact key l [] []

omit [DecidableEq α] [DecidableEq β] in
theorem top_map (h : Keeps f) (l : List α) : ∀ a, top (f a) (l.map f) = f (top a l) := by
  induction l with
  | nil => intro a; rfl
  | cons x l ih =>
    intro a
    have := ih (if a ≤ x then x else a)
    simp only [top, List.map_cons, List.foldl_cons, h.le] at this ⊢
    rw [← this]
    congr 1
    split <;> rfl

theorem closed_map (h : Keeps f) (l : List α) : closed (l.map f) = (closed l).map f := by
  cases l with
  | nil => rfl
  | cons a t =>
    have e : ∀ m : α, (fun y : β => decide (y ≠ f m)) ∘ f = fun x => decide (x ≠ m) := by
      intro m; funext x; simp [h.eq]
    change closed (f a :: t.map f) = _
    simp only [closed]
    rw [top_map h, ← List.map_cons, List.dropWhile_map, List.takeWhile_map, e]
    simp

/-- **The count does not depend on the unit**: a function that keeps the order and the comparisons
of distances (a factor above 0) maps the cycles to the cycles. -/
theorem cycles_map (h : Keeps f) (r : Bool) (l : List α) :
    cycles r (l.map f) =
      ((cycles r l).1.map (Prod.map f f), (cycles r l).2.map (Prod.map f f)) := by
  have e : (if r = true then closed (l.map f) else l.map f) =
      (if r = true then closed l else l).map f := by
    split
    · exact closed_map h l
    · rfl
  simp only [cycles]
  rw [e, turning_map h, count_map h, Prod.mk.injEq]
  exact ⟨rfl, by rw [← List.map_tail, List.zip_map]⟩

end Map

/-- Multiplying by a number above 0 is a change of unit. -/
theorem keeps_mul {α : Type u} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] {c : α}
    (hc : 0 < c) : Keeps (fun x : α => c * x) where
  le x y := mul_le_mul_iff_right₀ hc
  eq x y := mul_right_inj' hc.ne'
  gap a b c' d := by
    have e : ∀ x y : α, gap (c * x) (c * y) = c * gap x y := fun x y => by
      simp only [gap, mul_le_mul_iff_right₀ hc]
      split <;> ring
    simp only [e, mul_le_mul_iff_right₀ hc]

theorem Keeps.comp {α β γ : Type*} [LE α] [DecidableLE α] [Sub α] [LE β] [DecidableLE β]
    [Sub β] [LE γ] [DecidableLE γ] [Sub γ]
    {g : β → γ} {f : α → β} (hg : Keeps g) (hf : Keeps f) : Keeps (g ∘ f) where
  le _ _ := (hg.le _ _).trans (hf.le _ _)
  eq _ _ := (hg.eq _ _).trans (hf.eq _ _)
  gap _ _ _ _ := (hg.gap _ _ _ _).trans (hf.gap _ _ _ _)

theorem gap_eq_abs {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α] (x y : α) :
    gap x y = |x - y| := by
  unfold gap
  split
  · rename_i h; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
  · rename_i h; rw [abs_of_nonneg (sub_nonneg.mpr (not_le.mp h).le)]

/-! ### Every turning point once -/

section Perm

variable {α : Type u} [LE α] [DecidableLE α] [Sub α]

/-- The two points of each cycle, in one list. -/
def ends (l : List (α × α)) : List α := l.flatMap fun c => [c.1, c.2]

theorem feed_perm (d : α) : ∀ (s : List α) (out : List (α × α)),
    ((feed d s out).1 ++ ends (feed d s out).2).Perm (d :: s ++ ends out)
  | c :: b :: a :: t, out => by
    rw [feed]
    split
    · refine (feed_perm d (a :: t) ((b, c) :: out)).trans ?_
      have e : ends ((b, c) :: out) = [b, c] ++ ends out := rfl
      rw [e, ← List.append_assoc]
      refine List.Perm.append_right _ ?_
      have h1 : (d :: a :: t ++ [b, c]).Perm ([b, c] ++ (d :: a :: t)) := List.perm_append_comm
      refine h1.trans ?_
      have h2 : (b :: c :: d :: a :: t).Perm (c :: b :: d :: a :: t) := List.Perm.swap _ _ _
      refine h2.trans ?_
      have h3 : (b :: d :: a :: t).Perm (d :: b :: a :: t) := List.Perm.swap _ _ _
      exact (h3.cons c).trans (List.Perm.swap _ _ _)
    · exact List.Perm.refl _
  | [], out => List.Perm.refl _
  | [c], out => List.Perm.refl _
  | [c, b], out => List.Perm.refl _

/-- **Every turning point is counted exactly once**: the points left open and the two points of each
closed cycle are, together, the points of the list. -/
theorem count_perm (l : List α) : ((count l).1 ++ ends (count l).2).Perm l := by
  have key : ∀ (l s : List α) (out : List (α × α)),
      ((l.foldl (fun r d => feed d r.1 r.2) (s, out)).1 ++
        ends (l.foldl (fun r d => feed d r.1 r.2) (s, out)).2).Perm (l ++ (s ++ ends out)) := by
    intro l
    induction l with
    | nil => intro s out; exact List.Perm.refl _
    | cons x l ih =>
      intro s out
      rw [List.foldl_cons]
      refine (ih _ _).trans (((feed_perm x s out).append_left l).trans ?_)
      exact List.perm_middle
  simpa [count, ends] using key l [] []

/-- So a list of `n` points gives `n = residue + 2 · cycles`. -/
theorem count_length (l : List α) : (count l).1.length + 2 * (count l).2.length = l.length := by
  have h := (count_perm l).length_eq
  have e : ∀ o : List (α × α), (ends o).length = 2 * o.length := by
    intro o
    induction o with
    | nil => rfl
    | cons c o ih => simp only [ends, List.flatMap_cons, List.length_append] at ih ⊢; simp; omega
  rwa [List.length_append, e] at h

end Perm

/-! ### The turning points -/

section Turning

variable {α : Type u} [LinearOrder α]

/-- Every point between two others is a peak or a valley, and neighbours differ. -/
def Turns (l : List α) : Prop :=
  (∀ a b, [a, b] <:+: l → a ≠ b) ∧
    ∀ a b c, [a, b, c] <:+: l → (a < b ∧ c < b) ∨ (b < a ∧ b < c)

theorem turns_nil : Turns ([] : List α) := by
  constructor <;> intros <;> simp_all

theorem turns_one (x : α) : Turns [x] := by
  constructor
  · intro a b h; have := h.length_le; simp at this
  · intro a b c h; have := h.length_le; simp at this

theorem Turns.tail {x : α} {l : List α} (h : Turns (x :: l)) : Turns l :=
  ⟨fun a b hl => h.1 a b (List.infix_cons hl), fun a b c hl => h.2 a b c (List.infix_cons hl)⟩

theorem turns_cons_cons {x b : α} {t : List α} (h : Turns (b :: t)) (hx : x ≠ b)
    (hc : ∀ c t', t = c :: t' → (x < b ∧ c < b) ∨ (b < x ∧ b < c)) : Turns (x :: b :: t) := by
  constructor
  · intro p q hl
    rcases List.infix_cons_iff.mp hl with hl | hl
    · obtain ⟨u, hu⟩ := hl
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hu
      rw [hu.1, hu.2.1]; exact hx
    · exact h.1 p q hl
  · intro p q r hl
    rcases List.infix_cons_iff.mp hl with hl | hl
    · obtain ⟨u, hu⟩ := hl
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hu
      rw [hu.1, hu.2.1]
      exact hc r u hu.2.2.symm
    · exact h.2 p q r hl

theorem turns_addPoint (x : α) : ∀ s : List α, Turns s → Turns (addPoint x s)
  | [], _ => turns_one x
  | [a], h => by
    rw [addPoint]
    split
    · exact h
    · rename_i hx; exact turns_cons_cons h hx (by simp)
  | a :: b :: t, h => by
    have hab : a ≠ b := h.1 a b ⟨[], t, rfl⟩
    rw [addPoint]
    split
    · exact h
    · rename_i hx
      split
      · rename_i hd
        refine turns_cons_cons h.tail ?_ ?_
        · rintro rfl
          rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hab (le_antisymm h2 h1)
          · exact hab (le_antisymm h2 h1)
        · rintro c t' rfl
          rcases h.2 a b c ⟨[], t', rfl⟩ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rcases hd with ⟨h3, _⟩ | ⟨h3, _⟩
            · exact absurd h1 (not_lt.mpr h3)
            · exact Or.inl ⟨h3.trans_lt h1, h2⟩
          · rcases hd with ⟨_, h3⟩ | ⟨_, h3⟩
            · exact Or.inr ⟨h1.trans_le h3, h2⟩
            · exact absurd h1 (not_lt.mpr h3)
      · rename_i hd
        refine turns_cons_cons h hx ?_
        rintro c t' ht
        simp only [List.cons.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        rcases lt_or_gt_of_ne hx with h1 | h1
        · refine Or.inl ⟨h1, lt_of_not_ge fun h2 => hd (Or.inr ⟨h1.le, h2⟩)⟩
        · refine Or.inr ⟨h1, lt_of_not_ge fun h2 => hd (Or.inl ⟨h2, h1.le⟩)⟩

/-- **Every turning point between two others is a peak or a valley**, and no two neighbours are
equal. -/
theorem turning_changes (l : List α) : Turns (turning l) := by
  have key : ∀ (l s : List α), Turns s → Turns (l.foldl (fun s x => addPoint x s) s) := by
    intro l
    induction l with
    | nil => intro s h; exact h
    | cons x l ih => intro s h; exact ih _ (turns_addPoint x s h)
  have h := key l [] turns_nil
  have rev : ∀ p : List α, p <:+: turning l →
      p.reverse <:+: l.foldl (fun s x => addPoint x s) [] := by
    intro p hp
    have := List.reverse_infix.mpr hp
    rwa [turning, List.reverse_reverse] at this
  exact ⟨fun a b hl => (h.1 b a (rev _ hl)).symm, fun a b c hl => (h.2 c b a (rev _ hl)).imp
    And.symm And.symm⟩

end Turning

end Rainflow

end Englib
