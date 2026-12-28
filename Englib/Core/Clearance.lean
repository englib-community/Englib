/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Clearance.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Clearance of moves from triangles

A tool moves along a segment. Is it never nearer than its radius to a set of triangles, for every
point of the move and every point of the triangles? The triangles stand in a tree of boxes, so a
move is compared with its neighbours only.

## Main results

* `clear_sound`: the segment and one triangle.
* `Tree.clear_sound`: the segment and every triangle of a tree.

## Summary

- Contents: moves of a tool (a segment) against triangles, in a tree of boxes
- Results: **a move stays at least a radius away from every triangle**, at every point of the move

## Field

ANZSRC 2020 `401408`
-/

@[expose] public section

namespace Englib.Core.Clearance

/-- `(x, y)` is a point of the segment `p q`. -/
def OnMove (p q : Pt) (x y : ℝ) : Prop :=
  ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x = p.x + s * (q.x - p.x) ∧ y = p.y + s * (q.y - p.y)

/-- `(x, y)` is a point of the triangle, inside or on its sides. -/
def InTri (t : Tri) (x y : ℝ) : Prop :=
  ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧
    x = u * t.a.x + v * t.b.x + w * t.c.x ∧ y = u * t.a.y + v * t.b.y + w * t.c.y

/-- The points `(x, y)` and `(x', y')` are at least `r` apart. -/
def Apart (r : Int) (x y x' y' : ℝ) : Prop := (r : ℝ) ^ 2 ≤ (x - x') ^ 2 + (y - y') ^ 2

/-- One direction is enough. -/
lemma apart_sound {p q : Pt} {r : Int} {t : Tri} {nx ny : Int} (h : apart p q r t nx ny = true)
    {x y x' y' : ℝ} (hm : OnMove p q x y) (ht : InTri t x' y') : Apart r x y x' y' := by
  simp only [apart, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hg, hr⟩ := h
  set lo := min (dot nx ny p) (dot nx ny q) with hlo
  set hi := max (dot nx ny t.a) (max (dot nx ny t.b) (dot nx ny t.c)) with hhi
  have h1 : (lo : ℝ) ≤ nx * p.x + ny * p.y := by
    have : lo ≤ dot nx ny p := min_le_left _ _
    exact_mod_cast this
  have h2 : (lo : ℝ) ≤ nx * q.x + ny * q.y := by
    have : lo ≤ dot nx ny q := min_le_right _ _
    exact_mod_cast this
  have h3 : (nx * t.a.x + ny * t.a.y : ℝ) ≤ hi := by
    have : dot nx ny t.a ≤ hi := le_max_left _ _
    exact_mod_cast this
  have h4 : (nx * t.b.x + ny * t.b.y : ℝ) ≤ hi := by
    have : dot nx ny t.b ≤ hi := (le_max_left _ _).trans (le_max_right _ _)
    exact_mod_cast this
  have h5 : (nx * t.c.x + ny * t.c.y : ℝ) ≤ hi := by
    have : dot nx ny t.c ≤ hi := (le_max_right _ _).trans (le_max_right _ _)
    exact_mod_cast this
  obtain ⟨s, hs0, hs1, rfl, rfl⟩ := hm
  obtain ⟨u, v, w, hu, hv, hw, huvw, rfl, rfl⟩ := ht
  obtain rfl : u = 1 - v - w := by linarith
  -- the gap along the direction
  have hgap : ((lo - hi : Int) : ℝ) ≤
      nx * ((p.x + s * (q.x - p.x)) - ((1 - v - w) * t.a.x + v * t.b.x + w * t.c.x)) +
        ny * ((p.y + s * (q.y - p.y)) - ((1 - v - w) * t.a.y + v * t.b.y + w * t.c.y)) := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hs1), mul_le_mul_of_nonneg_left h2 hs0,
      mul_le_mul_of_nonneg_left h3 hu, mul_le_mul_of_nonneg_left h4 hv,
      mul_le_mul_of_nonneg_left h5 hw]
  have hg' : (0 : ℝ) < ((lo - hi : Int) : ℝ) := by exact_mod_cast hg
  have hr' : (r : ℝ) * r * (nx * nx + ny * ny) ≤ ((lo - hi : Int) : ℝ) * ((lo - hi : Int) : ℝ) := by
    exact_mod_cast hr
  generalize ((lo - hi : Int) : ℝ) = g at hgap hg' hr'
  unfold Apart
  generalize (p.x + s * (q.x - p.x) - ((1 - v - w) * t.a.x + v * t.b.x + w * t.c.x) : ℝ) =
    dx at hgap ⊢
  generalize (p.y + s * (q.y - p.y) - ((1 - v - w) * t.a.y + v * t.b.y + w * t.c.y) : ℝ) =
    dy at hgap ⊢
  -- Cauchy-Schwarz
  have hn : (0 : ℝ) < nx * nx + ny * ny := by
    rcases (add_nonneg (mul_self_nonneg (nx : ℝ)) (mul_self_nonneg (ny : ℝ))).eq_or_lt with h | h
    · have hx : (nx : ℝ) = 0 :=
        mul_self_eq_zero.1 (by linarith [mul_self_nonneg (nx : ℝ), mul_self_nonneg (ny : ℝ)])
      have hy : (ny : ℝ) = 0 :=
        mul_self_eq_zero.1 (by linarith [mul_self_nonneg (nx : ℝ), mul_self_nonneg (ny : ℝ)])
      rw [hx, hy] at hgap; linarith
    · exact h
  have hcs : g * g ≤ (nx * nx + ny * ny) * (dx ^ 2 + dy ^ 2) := by
    nlinarith [mul_self_le_mul_self hg'.le hgap, mul_self_nonneg ((nx : ℝ) * dy - ny * dx)]
  exact le_of_mul_le_mul_left (by linarith) hn

/-- **A move and a triangle**: every point of the move is at least `r` from every point of the
triangle. -/
theorem clear_sound {p q : Pt} {r : Int} {t : Tri} (h : clear p q r t = true) {x y x' y' : ℝ}
    (hm : OnMove p q x y) (ht : InTri t x' y') : Apart r x y x' y' := by
  simp only [clear, Bool.or_eq_true] at h
  rcases h with ((((((((((h | h) | h | h) | h | h) | h | h) | h) | h) | h) | h) | h) | h) <;>
    exact apart_sound h hm ht

/-- A point of the triangle lies in a box that holds its corners. -/
lemma Box.mem_of_holdsTri {b : Box} {t : Tri} (h : b.holdsTri t = true) {x y : ℝ}
    (ht : InTri t x y) : (b.x0 : ℝ) ≤ x ∧ x ≤ b.x1 ∧ (b.y0 : ℝ) ≤ y ∧ y ≤ b.y1 := by
  simp only [Box.holdsTri, Box.holds, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, ⟨⟨b1, b2⟩, b3⟩, b4⟩, ⟨⟨c1, c2⟩, c3⟩, c4⟩ := h
  obtain ⟨u, v, w, hu, hv, hw, huvw, rfl, rfl⟩ := ht
  obtain rfl : u = 1 - v - w := by linarith
  have key : ∀ {l h a b c : Int}, l ≤ a → l ≤ b → l ≤ c → a ≤ h → b ≤ h → c ≤ h →
      (l : ℝ) ≤ (1 - v - w) * a + v * b + w * c ∧ (1 - v - w) * a + v * b + w * c ≤ h := by
    intro l h a b c h1 h2 h3 h4 h5 h6
    have h1' : (l : ℝ) ≤ a := by exact_mod_cast h1
    have h2' : (l : ℝ) ≤ b := by exact_mod_cast h2
    have h3' : (l : ℝ) ≤ c := by exact_mod_cast h3
    have h4' : (a : ℝ) ≤ h := by exact_mod_cast h4
    have h5' : (b : ℝ) ≤ h := by exact_mod_cast h5
    have h6' : (c : ℝ) ≤ h := by exact_mod_cast h6
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1' hu, mul_le_mul_of_nonneg_left h2' hv,
      mul_le_mul_of_nonneg_left h3' hw, mul_le_mul_of_nonneg_left h4' hu,
      mul_le_mul_of_nonneg_left h5' hv, mul_le_mul_of_nonneg_left h6' hw]
  exact ⟨(key a1 b1 c1 a2 b2 c2).1, (key a1 b1 c1 a2 b2 c2).2, (key a3 b3 c3 a4 b4 c4).1,
    (key a3 b3 c3 a4 b4 c4).2⟩

/-- A box that lies in another passes on what it holds. -/
lemma Box.holdsTri_of_inside {b c : Box} {t : Tri} (h : b.inside c = true)
    (ht : b.holdsTri t = true) : c.holdsTri t = true := by
  simp only [Box.inside, Box.holdsTri, Box.holds, Bool.and_eq_true, decide_eq_true_eq] at *
  omega

/-- Every triangle of a tree within a box lies in the box. -/
lemma Tree.holds_of_within {T : Tree} : ∀ {b : Box}, T.within b = true → ∀ t ∈ T.tris,
    b.holdsTri t = true := by
  induction T with
  | empty => intro b _ t ht; simp [Tree.tris] at ht
  | leaf s => intro b h t ht; simp only [Tree.tris, List.mem_singleton] at ht; subst ht; exact h
  | node c l r hl hr =>
    intro b h t ht
    simp only [Tree.within, Bool.and_eq_true] at h
    simp only [Tree.tris, List.mem_append] at ht
    exact Box.holdsTri_of_inside h.1.1 (ht.elim (hl h.1.2 t) (hr h.2 t))

/-- A tree within a box is in order itself. -/
lemma Tree.ok_of_within {T : Tree} {b : Box} (h : T.within b = true) : T.ok = true := by
  cases T with
  | empty => rfl
  | leaf => rfl
  | node c l r => simp only [Tree.within, Tree.ok, Bool.and_eq_true] at *; exact ⟨h.1.2, h.2⟩

/-- A far box is far from every point of the move. -/
lemma Box.far_sound {b : Box} {p q : Pt} {r : Int} (hr : 0 ≤ r) (h : b.far p q r = true)
    {x y x' y' : ℝ} (hm : OnMove p q x y)
    (hb : (b.x0 : ℝ) ≤ x' ∧ x' ≤ b.x1 ∧ (b.y0 : ℝ) ≤ y' ∧ y' ≤ b.y1) : Apart r x y x' y' := by
  simp only [Box.far, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨s, hs0, hs1, rfl, rfl⟩ := hm
  obtain ⟨b1, b2, b3, b4⟩ := hb
  have hr' : (0 : ℝ) ≤ r := by exact_mod_cast hr
  -- a coordinate of the move lies between those of its ends
  have key : ∀ (a c : Int), ((min a c : Int) : ℝ) ≤ a + s * (c - a) ∧
      (a + s * (c - a) : ℝ) ≤ ((max a c : Int) : ℝ) := by
    intro a c
    have h1 : ((min a c : Int) : ℝ) ≤ a := by exact_mod_cast min_le_left a c
    have h2 : ((min a c : Int) : ℝ) ≤ c := by exact_mod_cast min_le_right a c
    have h3 : (a : ℝ) ≤ ((max a c : Int) : ℝ) := by exact_mod_cast le_max_left a c
    have h4 : (c : ℝ) ≤ ((max a c : Int) : ℝ) := by exact_mod_cast le_max_right a c
    constructor <;> nlinarith
  obtain ⟨x1, x2⟩ := key p.x q.x
  obtain ⟨y1, y2⟩ := key p.y q.y
  have sq : ∀ {d e : ℝ}, (r : ℝ) ≤ d ∨ (r : ℝ) ≤ -d → (r : ℝ) ^ 2 ≤ d ^ 2 + e ^ 2 := by
    rintro d e (h | h) <;> nlinarith [sq_nonneg e]
  unfold Apart
  rcases h with ((h | h) | h) | h
  · have h' : ((max p.x q.x : Int) : ℝ) + r ≤ b.x0 := by exact_mod_cast h
    exact sq (Or.inr (by linarith))
  · have h' : (b.x1 : ℝ) + r ≤ ((min p.x q.x : Int) : ℝ) := by exact_mod_cast h
    exact sq (Or.inl (by linarith))
  · have h' : ((max p.y q.y : Int) : ℝ) + r ≤ b.y0 := by exact_mod_cast h
    rw [add_comm]; exact sq (Or.inr (by linarith))
  · have h' : (b.y1 : ℝ) + r ≤ ((min p.y q.y : Int) : ℝ) := by exact_mod_cast h
    rw [add_comm]; exact sq (Or.inl (by linarith))

/-- **A move and every triangle of a tree**: every point of the move is at least `r` from every
point of every triangle. -/
theorem Tree.clear_sound {p q : Pt} {r : Int} (hr : 0 ≤ r) {T : Tree} (hT : T.ok = true)
    (h : T.clear p q r = true) {x y x' y' : ℝ} (hm : OnMove p q x y) :
    ∀ t ∈ T.tris, InTri t x' y' → Apart r x y x' y' := by
  induction T with
  | empty => intro t ht; simp [Tree.tris] at ht
  | leaf s =>
    intro t ht hi
    simp only [Tree.tris, List.mem_singleton] at ht; subst ht
    exact Clearance.clear_sound h hm hi
  | node b l u hl hu =>
    intro t ht hi
    simp only [Tree.ok, Bool.and_eq_true] at hT
    simp only [Tree.tris, List.mem_append] at ht
    simp only [Tree.clear, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact Box.far_sound hr h hm (Box.mem_of_holdsTri
        (ht.elim (Tree.holds_of_within hT.1 t) (Tree.holds_of_within hT.2 t)) hi)
    · exact ht.elim (fun ht => hl (Tree.ok_of_within hT.1) h.1 t ht hi)
        (fun ht => hu (Tree.ok_of_within hT.2) h.2 t ht hi)

end Englib.Core.Clearance
