/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Manufacturing.Print.Defs
public import Englib.Manufacturing.Print
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Every line of a printing program rests on something

A line that hangs in the air does not print. For each line that pushes plastic out and goes
somewhere, the checker shows that it rests on the bed, or that each point of it is near the line of
another move that came before and tops out at the height of its bottom.

## Main definitions

* `PMove.Rests`: the claim for one move.

## Main statements

* `checkRest_sound`: if `checkRest` says yes, every move rests on something.

## What this does not say

That the plastic of a line that is near the line below it really bonds to it, that an overhang of
the stated size prints well on a real machine, or that the part is good. The overhang is a
parameter of the process.

## Summary

- Contents: the lines of a printing program against the lines below them
- Results: **every line that extrudes rests on the bed or is within the stated overhang of a line
  below it, at every one of its points**

## Field

ANZSRC 2020 `401408`
-/

@[expose] public section

namespace Englib.Manufacturing.Print

open Englib.Manufacturing.Cnc (P3)
open Englib.Core.Clearance (Pt Prism Tree isqrtDown)

/-- The point `s` is between two fractions: `lo ≤ s ≤ hi`. -/
def Fits (iv : Frac × Frac) (s : ℝ) : Prop :=
  (iv.1.1 : ℝ) ≤ s * iv.1.2 ∧ s * iv.2.2 ≤ iv.2.1

/-- Both denominators of an interval are positive. -/
def Pos (iv : Frac × Frac) : Prop := 0 < iv.1.2 ∧ 0 < iv.2.2

lemma Frac.max_pos {a b : Frac} (ha : 0 < a.2) (hb : 0 < b.2) : 0 < (Frac.max a b).2 := by
  unfold Frac.max; split <;> assumption

lemma Frac.min_pos {a b : Frac} (ha : 0 < a.2) (hb : 0 < b.2) : 0 < (Frac.min a b).2 := by
  unfold Frac.min; split <;> assumption

/-- `a ≤ b` as fractions means it for the real numbers. -/
lemma Frac.le_real {a b : Frac} (ha : 0 < a.2) (hb : 0 < b.2) (h : a.le b = true) {s : ℝ}
    (hs : (b.1 : ℝ) ≤ s * b.2) : (a.1 : ℝ) ≤ s * a.2 := by
  simp only [Frac.le, decide_eq_true_eq] at h
  have h' : (a.1 : ℝ) * b.2 ≤ b.1 * a.2 := by exact_mod_cast h
  have ha' : (0 : ℝ) < a.2 := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b.2 := by exact_mod_cast hb
  by_contra hc
  push Not at hc
  nlinarith [mul_lt_mul_of_pos_right hc hb', mul_le_mul_of_nonneg_left hs ha'.le]

/-- `a ≤ b` as fractions means it for the real numbers (upper side). -/
lemma Frac.le_real' {a b : Frac} (ha : 0 < a.2) (hb : 0 < b.2) (h : a.le b = true) {s : ℝ}
    (hs : s * a.2 ≤ a.1) : s * b.2 ≤ b.1 := by
  simp only [Frac.le, decide_eq_true_eq] at h
  have h' : (a.1 : ℝ) * b.2 ≤ b.1 * a.2 := by exact_mod_cast h
  have ha' : (0 : ℝ) < a.2 := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b.2 := by exact_mod_cast hb
  by_contra hc
  push Not at hc
  nlinarith [mul_lt_mul_of_pos_right hc ha', mul_le_mul_of_nonneg_left hs hb'.le]

lemma lower_ok {lo : Frac} {α β : Int} (hl : 0 < lo.2) (hb : 0 < β) {s : ℝ}
    (h : ((Frac.max lo (-α, β)).1 : ℝ) ≤ s * (Frac.max lo (-α, β)).2) :
    (lo.1 : ℝ) ≤ s * lo.2 ∧ 0 ≤ (α : ℝ) + s * β := by
  unfold Frac.max at h
  have hb' : (0 : ℝ) < β := by exact_mod_cast hb
  have hl' : (0 : ℝ) < lo.2 := by exact_mod_cast hl
  split at h
  · rename_i hle
    simp only [Int.cast_neg] at h
    exact ⟨Frac.le_real hl hb hle (by simpa using h), by linarith⟩
  · rename_i hle
    simp only [Frac.le, decide_eq_true_eq, not_le, Int.neg_mul] at hle
    have hle' : ((-α : Int) : ℝ) * lo.2 < lo.1 * β := by
      have : (-α * lo.2 : Int) < lo.1 * β := by simpa using hle
      exact_mod_cast this
    refine ⟨h, ?_⟩
    push_cast at hle'
    nlinarith [mul_le_mul_of_nonneg_right h hb'.le]

lemma upper_ok {hi : Frac} {α β : Int} (hh : 0 < hi.2) (hb : β < 0) {s : ℝ}
    (h : s * (Frac.min hi (α, -β)).2 ≤ (Frac.min hi (α, -β)).1) :
    s * hi.2 ≤ hi.1 ∧ 0 ≤ (α : ℝ) + s * β := by
  unfold Frac.min at h
  have hb' : (0 : ℝ) < -β := by exact_mod_cast (by omega : 0 < -β)
  have hh' : (0 : ℝ) < hi.2 := by exact_mod_cast hh
  split at h
  · rename_i hle
    simp only [Frac.le, decide_eq_true_eq] at hle
    have hle' : (hi.1 : ℝ) * (-β : Int) ≤ α * hi.2 := by exact_mod_cast hle
    push_cast at hle'
    refine ⟨h, ?_⟩
    have h1 : s * hi.2 * (-β) ≤ hi.1 * (-β) := mul_le_mul_of_nonneg_right h hb'.le
    nlinarith
  · rename_i hle
    simp only [Frac.le, decide_eq_true_eq, not_le] at hle
    have hle' : (α : ℝ) * hi.2 < hi.1 * (-β : Int) := by exact_mod_cast hle
    push_cast at hle'
    simp only at h
    have h2 : s * (-β) ≤ α := by push_cast at h; exact h
    refine ⟨?_, by linarith⟩
    by_contra hc
    push Not at hc
    nlinarith [mul_lt_mul_of_pos_right hc hb', mul_le_mul_of_nonneg_right h2 hh'.le]

/-- **The cut is right**: what is left of the interval satisfies the inequality and the interval. -/
theorem clip_sound {α β : Int} {iv r : Frac × Frac} (hiv : Pos iv) (h : clip α β iv = some r) :
    Pos r ∧ ∀ s : ℝ, Fits r s → Fits iv s ∧ 0 ≤ (α : ℝ) + s * β := by
  obtain ⟨hl, hh⟩ := hiv
  obtain ⟨lo, hi⟩ := iv
  simp only at hl hh
  unfold clip at h
  by_cases hb : 0 < β
  · simp only [hb, ite_true] at h
    split at h
    · simp at h
    · split at h
      · simp only [Option.some.injEq] at h
        subst h
        refine ⟨⟨Frac.max_pos hl hb, hh⟩, fun s ⟨h1, h2⟩ => ?_⟩
        obtain ⟨a1, a2⟩ := lower_ok hl hb h1
        exact ⟨⟨a1, h2⟩, a2⟩
      · simp at h
  · by_cases hb2 : β < 0
    · simp only [hb, hb2, ite_true, ite_false] at h
      split at h
      · simp at h
      · split at h
        · simp only [Option.some.injEq] at h
          subst h
          refine ⟨⟨hl, Frac.min_pos hh (by simpa using hb2)⟩, fun s ⟨h1, h2⟩ => ?_⟩
          obtain ⟨a1, a2⟩ := upper_ok hh hb2 h2
          exact ⟨⟨h1, a1⟩, a2⟩
        · simp at h
    · have hb0 : β = 0 := by omega
      subst hb0
      simp only [lt_irrefl, ite_false] at h
      by_cases ha : 0 ≤ α
      · simp only [ha, ite_true] at h
        split at h
        · simp at h
        · split at h
          · simp only [Option.some.injEq] at h
            subst h
            exact ⟨⟨hl, hh⟩, fun s hs => ⟨hs, by simpa using (by exact_mod_cast ha : (0 : ℝ) ≤ α)⟩⟩
          · simp at h
      · simp [ha] at h

/-- A point of the rectangle round the segment `p q` is within `ρ` of a point of the segment. -/
lemma near_of_rect {ux uy dx dy dd w ρ ld : ℝ} (hdd : 0 < dd)
    (hld : ld ^ 2 ≤ dd) (hw : w = ρ * ld) (hdd' : dd = dx ^ 2 + dy ^ 2)
    (hc1 : -w ≤ dx * uy - dy * ux) (hc2 : dx * uy - dy * ux ≤ w)
    (he1 : 0 ≤ ux * dx + uy * dy) (he2 : ux * dx + uy * dy ≤ dd) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (ux - t * dx) ^ 2 + (uy - t * dy) ^ 2 ≤ ρ ^ 2 := by
  refine ⟨(ux * dx + uy * dy) / dd, div_nonneg he1 hdd.le, (div_le_one hdd).2 he2, ?_⟩
  have key : (ux - (ux * dx + uy * dy) / dd * dx) ^ 2 + (uy - (ux * dx + uy * dy) / dd * dy) ^ 2 =
      (dx * uy - dy * ux) ^ 2 / dd := by
    field_simp
    rw [hdd']
    ring
  rw [key, div_le_iff₀ hdd]
  have h1 : (dx * uy - dy * ux) ^ 2 ≤ w ^ 2 := sq_le_sq' hc1 hc2
  have h2 : w ^ 2 = ρ ^ 2 * ld ^ 2 := by rw [hw]; ring
  nlinarith [mul_le_mul_of_nonneg_left hld (sq_nonneg ρ)]

/-- **The rectangle is right**: every `s` that the interval keeps is in `[0, 1]`, and the point
`a + s (b - a)` is within `ρ` of a point of the segment `p q`. -/
theorem rectCover_sound {a b p q : Pt} {ρ : Int} {r : Frac × Frac}
    (h : rectCover a b p q ρ = some r) :
    Pos r ∧ ∀ s : ℝ, Fits r s → 0 ≤ s ∧ s ≤ 1 ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      ((a.x : ℝ) + s * (b.x - a.x) - (p.x + t * (q.x - p.x))) ^ 2 +
        ((a.y : ℝ) + s * (b.y - a.y) - (p.y + t * (q.y - p.y))) ^ 2 ≤ (ρ : ℝ) ^ 2 := by
  unfold rectCover at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  split at h
  · simp at h
  · rename_i hguard
    simp only [not_or, not_lt, not_le] at hguard
    obtain ⟨⟨hdd, hld⟩, hρ⟩ := hguard
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨iv0, h0, iv1, h1, iv2, h2, iv3, h3, h4⟩ := h
    have e0 : iv0 = ((0, 1), (1, 1)) := (Option.some.inj h0).symm
    have P0 : Pos iv0 := by subst e0; exact ⟨by decide, by decide⟩
    obtain ⟨P1, f1⟩ := clip_sound P0 h1
    obtain ⟨P2, f2⟩ := clip_sound P1 h2
    obtain ⟨P3, f3⟩ := clip_sound P2 h3
    obtain ⟨P4, f4⟩ := clip_sound P3 h4
    refine ⟨P4, fun s hs => ?_⟩
    obtain ⟨hs3, i4⟩ := f4 s hs
    obtain ⟨hs2, i3⟩ := f3 s hs3
    obtain ⟨hs1, i2⟩ := f2 s hs2
    obtain ⟨hs0, i1⟩ := f1 s hs1
    subst e0
    obtain ⟨z0, z1⟩ := hs0
    simp only [mul_one, Int.cast_zero, Int.cast_one] at z0 z1
    refine ⟨by simpa using z0, by simpa using z1, ?_⟩
    have hld' : ((Englib.Core.Clearance.isqrtDown ((q.x - p.x) * (q.x - p.x) +
        (q.y - p.y) * (q.y - p.y)).toNat : Nat) : ℤ) ^ 2 ≤
        (q.x - p.x) * (q.x - p.x) + (q.y - p.y) * (q.y - p.y) := by
      nlinarith
    generalize ((isqrtDown ((q.x - p.x) * (q.x - p.x) + (q.y - p.y) * (q.y - p.y)).toNat : ℕ) : ℤ)
      = L at hld' i1 i2
    have hL : (L : ℝ) ^ 2 ≤ ((q.x : ℝ) - p.x) ^ 2 + ((q.y : ℝ) - p.y) ^ 2 := by
      have : ((L ^ 2 : ℤ) : ℝ) ≤
          (((q.x - p.x) * (q.x - p.x) + (q.y - p.y) * (q.y - p.y) : ℤ) : ℝ) := by
        exact_mod_cast hld'
      push_cast at this
      nlinarith
    have hdd' : (0 : ℝ) < ((q.x : ℝ) - p.x) ^ 2 + ((q.y : ℝ) - p.y) ^ 2 := by
      have : (0 : ℝ) < (((q.x - p.x) * (q.x - p.x) + (q.y - p.y) * (q.y - p.y) : ℤ) : ℝ) := by
        exact_mod_cast hdd
      push_cast at this
      nlinarith
    push_cast at i1 i2 i3 i4
    obtain ⟨t, ht0, ht1, hle⟩ := near_of_rect (ux := (a.x : ℝ) + s * (b.x - a.x) - p.x)
      (uy := (a.y : ℝ) + s * (b.y - a.y) - p.y) (dx := (q.x : ℝ) - p.x) (dy := (q.y : ℝ) - p.y)
      (dd := ((q.x : ℝ) - p.x) ^ 2 + ((q.y : ℝ) - p.y) ^ 2) (w := (ρ : ℝ) * L) (ρ := (ρ : ℝ))
      (ld := (L : ℝ)) hdd' hL rfl rfl (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
    refine ⟨t, ht0, ht1, ?_⟩
    calc _ = ((a.x : ℝ) + s * (b.x - a.x) - p.x - t * ((q.x : ℝ) - p.x)) ^ 2 +
        ((a.y : ℝ) + s * (b.y - a.y) - p.y - t * ((q.y : ℝ) - p.y)) ^ 2 := by ring
      _ ≤ _ := hle

lemma Frac.max_cases (a b : Frac) : Frac.max a b = a ∨ Frac.max a b = b := by
  unfold Frac.max; split <;> simp

/-- The state of the sweep that covers `[0, 1]`: nothing yet, or `[0, c]` is covered. -/
def Inv (ps : List (Frac × Frac)) : Option Frac → Prop
  | none => True
  | some c => 0 < c.2 ∧ ∀ s : ℝ, 0 ≤ s → s * c.2 ≤ c.1 → ∃ iv ∈ ps, Fits iv s

/-- One step of the sweep keeps the state right. -/
lemma sweep_step {ps : List (Frac × Frac)} {cur : Option Frac} {iv : Frac × Frac}
    (hcur : Inv ps cur) (hiv : Pos iv) (hmem : iv ∈ ps) : Inv ps (sweepStep cur iv) := by
  obtain ⟨hl, hh⟩ := hiv
  cases cur with
  | none =>
    by_cases hle : iv.1.le (0, 1) = true
    · have e : sweepStep none iv = some iv.2 := by simp [sweepStep, hle]
      rw [e]
      refine ⟨hh, fun s hs0 hs => ⟨iv, hmem, ?_, hs⟩⟩
      exact Frac.le_real hl (by decide : 0 < ((0 : ℤ), (1 : ℤ)).2) hle (s := s)
        (by simpa using hs0)
    · have e : sweepStep none iv = none := by simp [sweepStep, hle]
      rw [e]; trivial
  | some c =>
    obtain ⟨hc, hcov⟩ := hcur
    by_cases hle : iv.1.le c = true
    · have e : sweepStep (some c) iv = some (Frac.max c iv.2) := by simp [sweepStep, hle]
      rw [e]
      refine ⟨Frac.max_pos hc hh, fun s hs0 hs => ?_⟩
      by_cases hsc : s * c.2 ≤ c.1
      · exact hcov s hs0 hsc
      · push Not at hsc
        refine ⟨iv, hmem, ?_, ?_⟩
        · have hc' : (c.1 : ℝ) < s * c.2 := hsc
          exact Frac.le_real hl hc hle (s := s) hc'.le
        · rcases Frac.max_cases c iv.2 with he | he
          · rw [he] at hs; exact absurd hs (not_le.2 hsc)
          · rw [he] at hs; exact hs
    · have e : sweepStep (some c) iv = some c := by simp [sweepStep, hle]
      rw [e]; exact ⟨hc, hcov⟩

/-- The sweep over a list of intervals keeps the state right. -/
lemma sweep_sound {ps : List (Frac × Frac)} (l : List (Frac × Frac)) (hl : ∀ iv ∈ l, iv ∈ ps)
    (hpos : ∀ iv ∈ l, Pos iv) :
    ∀ cur : Option Frac, Inv ps cur → Inv ps (l.foldl sweepStep cur) := by
  induction l with
  | nil => intro cur h; exact h
  | cons iv rest ih =>
    intro cur hcur
    exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) _
      (sweep_step hcur (hpos iv List.mem_cons_self) (hl iv List.mem_cons_self))

/-- **The cover is right**: if the intervals cover `[0, 1]` for `coversUnit`, every `s` in `[0, 1]`
is in one of them. -/
theorem coversUnit_sound {ivs : List (Frac × Frac)} (hpos : ∀ iv ∈ ivs, Pos iv)
    (h : coversUnit ivs = true) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : ∃ iv ∈ ivs, Fits iv s := by
  unfold coversUnit at h
  set sorted := ivs.mergeSort (fun x y => x.1.le y.1) with hsorted
  have hmem : ∀ iv, iv ∈ sorted ↔ iv ∈ ivs := fun iv => List.mem_mergeSort
  have hfold := sweep_sound sorted (fun iv hiv => (hmem iv).1 hiv)
    (fun iv hiv => hpos iv ((hmem iv).1 hiv)) none trivial
  dsimp only at h
  rcases hr : sorted.foldl sweepStep none with _ | c
  · rw [hr] at h; simp at h
  · rw [hr] at h hfold
    obtain ⟨hc, hcov⟩ := hfold
    simp only [Frac.le, decide_eq_true_eq] at h
    have h' : (1 : ℝ) * c.2 ≤ c.1 := by
      have : ((1 * c.2 : Int) : ℝ) ≤ ((c.1 * 1 : Int) : ℝ) := by exact_mod_cast h
      simpa using this
    have hc' : (0 : ℝ) < c.2 := by exact_mod_cast hc
    exact hcov s h0 (by nlinarith)

/-- The move is a line: it pushes plastic out, and goes sideways. -/
def PMove.IsLine (m : PMove) : Prop := m.extrudes = true ∧ (m.a.x ≠ m.b.x ∨ m.a.y ≠ m.b.y)

/-- **A line rests on something**: its bottom is at the bed (within the gap `tol`), or each point of
it is within `overhang` (across, in the plane) of a point of the line of an earlier move, a line
whose top is within `tol` of its bottom. -/
def PMove.Rests (bd : Bead) (rs : Rest) (moves : Array PMove) (k : Nat) (m : PMove) : Prop :=
  m.IsLine → m.bottom bd ≤ rs.bed + rs.tol ∨ ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
    ∃ i, ∃ hi : i < moves.size, i < k ∧ (moves[i]).IsLine ∧
      max (moves[i]).a.z (moves[i]).b.z - m.bottom bd ≤ rs.tol ∧
      m.bottom bd - max (moves[i]).a.z (moves[i]).b.z ≤ rs.tol ∧
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
        ((m.a.x : ℝ) + s * (m.b.x - m.a.x) -
            ((moves[i]).a.x + t * ((moves[i]).b.x - (moves[i]).a.x))) ^ 2 +
          ((m.a.y : ℝ) + s * (m.b.y - m.a.y) -
            ((moves[i]).a.y + t * ((moves[i]).b.y - (moves[i]).a.y))) ^ 2 ≤ (rs.overhang : ℝ) ^ 2

/-- A prism of `restPrisms` comes from a line of a move, born at its index. -/
lemma mem_restPrisms {moves : Array PMove} {c : Prism} (h : c ∈ restPrisms moves) :
    ∃ i, ∃ hi : i < moves.size, (moves[i]).IsLine ∧ c.born = i ∧
      c.t.a = ⟨(moves[i]).a.x, (moves[i]).a.y⟩ ∧ c.t.b = ⟨(moves[i]).b.x, (moves[i]).b.y⟩ ∧
      c.hi = max (moves[i]).a.z (moves[i]).b.z ∧ c.lo = max (moves[i]).a.z (moves[i]).b.z := by
  unfold restPrisms at h
  simp only [List.mem_flatMap, List.mem_range] at h
  obtain ⟨i, hi, hc⟩ := h
  have hget : moves[i]! = moves[i] := by simp [hi]
  rw [hget] at hc
  unfold PMove.restPrism at hc
  split at hc
  · rename_i hcond
    simp only [List.mem_singleton] at hc
    subst hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hcond
    refine ⟨i, hi, ⟨hcond.1, ?_⟩, rfl, rfl, rfl, rfl, rfl⟩
    rcases hcond.2 with h | h
    · exact Or.inl h
    · exact Or.inr h
  · simp at hc

/-- **Every line rests on something.** If `checkRest` says yes, every move that is a line rests on
the bed or on the lines below it. -/
theorem checkRest_sound {bd : Bead} {rs : Rest} {moves : Array PMove}
    (h : checkRest bd rs moves = true) :
    ∀ k (hk : k < moves.size), (moves[k]).Rests bd rs moves k := by
  unfold checkRest at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨⟨hok, hps⟩, hall⟩ := h
  intro k hk hline
  have hk' := hall k hk
  have hget : moves[k]! = moves[k] := by simp [hk]
  rw [hget] at hk'
  unfold restsOn at hk'
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hk'
  rcases hk' with (hnl | hbed) | hcov
  · exfalso
    obtain ⟨h1, h2⟩ := hline
    rw [h1] at hnl
    simp only [Bool.true_and, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hnl
    rcases h2 with h2 | h2
    · exact h2 hnl.1
    · exact h2 hnl.2
  · exact Or.inl hbed
  · right
    intro s hs0 hs1
    obtain ⟨C, hC, hcov'⟩ : ∃ C : List Prism, (∀ c ∈ C, c ∈ restPrisms moves ∧ c.born < k ∧
        (moves[k]).bottom bd - rs.tol ≤ c.hi ∧ c.lo ≤ (moves[k]).bottom bd + rs.tol) ∧
        coversUnit (C.filterMap fun c => rectCover ⟨(moves[k]).a.x, (moves[k]).a.y⟩
          ⟨(moves[k]).b.x, (moves[k]).b.y⟩ c.t.a c.t.b rs.overhang) = true := by
      refine ⟨_, fun c hc => ?_, hcov⟩
      obtain ⟨h1, h2, h3, h4⟩ := Tree.mem_collect hc
      rw [hps] at h1
      exact ⟨h1, h2, h3, h4⟩
    have hpos : ∀ iv ∈ C.filterMap (fun c => rectCover ⟨(moves[k]).a.x, (moves[k]).a.y⟩
        ⟨(moves[k]).b.x, (moves[k]).b.y⟩ c.t.a c.t.b rs.overhang), Pos iv := by
      intro iv hiv
      obtain ⟨c, _, hc⟩ := List.mem_filterMap.1 hiv
      exact (rectCover_sound hc).1
    obtain ⟨iv, hiv, hfit⟩ := coversUnit_sound hpos hcov' hs0 hs1
    obtain ⟨c, hcC, hc⟩ := List.mem_filterMap.1 hiv
    obtain ⟨_, hnear⟩ := rectCover_sound hc
    obtain ⟨_, _, t, ht0, ht1, hdist⟩ := hnear s hfit
    obtain ⟨hcm, hcb, hz0, hz1⟩ := hC c hcC
    obtain ⟨i, hi, hline_i, hborn, hta, htb, hhi, hlo⟩ := mem_restPrisms hcm
    refine ⟨i, hi, by omega, hline_i, by omega, by omega, t, ht0, ht1, ?_⟩
    rw [hta, htb] at hdist
    simpa using hdist

end Englib.Manufacturing.Print
