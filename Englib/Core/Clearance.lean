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
# Clearance of moves from prisms

A tool moves along a segment, or anywhere in a box. Is it never nearer than its radius to a set of
prisms (triangles of the plane between two heights), at every point of the move and of the prisms,
at the heights that matter? The prisms stand in a tree of boxes, so a move is compared with its
neighbours only.

## Main results

* `clear_sound`: the segment and one triangle.
* `Tree.clear_sound`: the segment and every prism of a tree.
* `Tree.clearBox_sound`: a box of the plane and every prism of a tree.

## Summary

- Contents: moves of a tool (a segment or a box) against prisms, in a tree of boxes
- Results: **a move stays at least a radius away from every prism**, at every point of the move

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

/-- A point of a tree of prisms: in one of its triangles, between its two heights. -/
def Tree.Holds (T : Tree) (x y z : ℝ) : Prop :=
  ∃ s ∈ T.prisms, (s.lo : ℝ) ≤ z ∧ z ≤ s.hi ∧ InTri s.t x y

/-- Corners of a triangle in a box: every point of the triangle is in the box. -/
lemma Box.mem_of_holds3 {b : Box} {t : Tri} (ha : b.holds t.a = true) (hb : b.holds t.b = true)
    (hc : b.holds t.c = true) {x y : ℝ} (ht : InTri t x y) :
    (b.x0 : ℝ) ≤ x ∧ x ≤ b.x1 ∧ (b.y0 : ℝ) ≤ y ∧ y ≤ b.y1 := by
  simp only [Box.holds, Bool.and_eq_true, decide_eq_true_eq] at ha hb hc
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := ha
  obtain ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩ := hb
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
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

/-- A point of the triangle of a prism lies in a box that holds the prism. -/
lemma Box.mem_of_holdsPrism {b : Box} {s : Prism} (h : b.holdsPrism s = true) {x y : ℝ}
    (ht : InTri s.t x y) : (b.x0 : ℝ) ≤ x ∧ x ≤ b.x1 ∧ (b.y0 : ℝ) ≤ y ∧ y ≤ b.y1 := by
  simp only [Box.holdsPrism, Bool.and_eq_true] at h
  exact Box.mem_of_holds3 h.1.1.1.1 h.1.1.1.2 h.1.1.2 ht

/-- A box that lies in another passes on what it holds. -/
lemma Box.holdsPrism_of_inside {b c : Box} {s : Prism} (h : b.inside c = true)
    (hs : b.holdsPrism s = true) : c.holdsPrism s = true := by
  simp only [Box.inside, Box.holdsPrism, Box.holds, Bool.and_eq_true, decide_eq_true_eq] at *
  omega

/-- Every prism of a tree within a box lies in the box. -/
lemma Tree.holds_of_within {T : Tree} : ∀ {b : Box}, T.within b = true → ∀ s ∈ T.prisms,
    b.holdsPrism s = true := by
  induction T with
  | empty => intro b _ s hs; simp [Tree.prisms] at hs
  | leaf p => intro b h s hs; simp only [Tree.prisms, List.mem_singleton] at hs; subst hs; exact h
  | node c l r hl hr =>
    intro b h s hs
    simp only [Tree.within, Bool.and_eq_true] at h
    simp only [Tree.prisms, List.mem_append] at hs
    exact Box.holdsPrism_of_inside h.1.1 (hs.elim (hl h.1.2 s) (hr h.2 s))

/-- A tree within a box is in order itself. -/
lemma Tree.ok_of_within {T : Tree} {b : Box} (h : T.within b = true) : T.ok = true := by
  cases T with
  | empty => rfl
  | leaf => rfl
  | node c l r => simp only [Tree.within, Tree.ok, Bool.and_eq_true] at *; exact ⟨h.1.2, h.2⟩

/-- The box of a prism holds it. -/
lemma Prism.holdsPrism_box (s : Prism) : s.box.holdsPrism s = true := by
  simp [Prism.box, Tri.box, Box.holdsPrism, Box.holds]

/-- A far box is far from every point of the move. -/
lemma Box.far_sound {b : Box} {p q : Pt} {r : Int} (hr : 0 ≤ r) (h : b.far p q r = true)
    {x y x' y' : ℝ} (hm : OnMove p q x y)
    (hb : (b.x0 : ℝ) ≤ x' ∧ x' ≤ b.x1 ∧ (b.y0 : ℝ) ≤ y' ∧ y' ≤ b.y1) : Apart r x y x' y' := by
  simp only [Box.far, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨s, hs0, hs1, rfl, rfl⟩ := hm
  obtain ⟨b1, b2, b3, b4⟩ := hb
  have hr' : (0 : ℝ) ≤ r := by exact_mod_cast hr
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

/-- **A move and every prism of a tree**: every point of the move is at least `r` from every point
of every prism of the tree, at the heights `z0 .. z1`. -/
theorem Tree.clear_sound {p q : Pt} {r z0 z1 : Int} (hr : 0 ≤ r) {T : Tree} (hT : T.ok = true)
    (h : T.clear p q r z0 z1 = true) {x y : ℝ} (hm : OnMove p q x y) :
    ∀ s ∈ T.prisms, ∀ x' y' z' : ℝ, InTri s.t x' y' → (s.lo : ℝ) ≤ z' → z' ≤ s.hi →
      (z0 : ℝ) ≤ z' → z' ≤ z1 → Apart r x y x' y' := by
  induction T with
  | empty => intro s hs; simp [Tree.prisms] at hs
  | leaf s0 =>
    intro s hs x' y' z' hi l1 l2 l3 l4
    simp only [Tree.prisms, List.mem_singleton] at hs; subst hs
    simp only [Tree.clear, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | h
    · have h' : (z1 : ℝ) < s.lo := by exact_mod_cast h
      linarith
    · have h' : (s.hi : ℝ) < z0 := by exact_mod_cast h
      linarith
    · exact Clearance.clear_sound h hm hi
  | node b l u hl hu =>
    intro s hs x' y' z' hi l1 l2 l3 l4
    simp only [Tree.ok, Bool.and_eq_true] at hT
    simp only [Tree.prisms, List.mem_append] at hs
    have hb : b.holdsPrism s = true :=
      hs.elim (Tree.holds_of_within hT.1 s) (Tree.holds_of_within hT.2 s)
    simp only [Box.holdsPrism, Bool.and_eq_true, decide_eq_true_eq] at hb
    have bz0 : (b.z0 : ℝ) ≤ s.lo := by exact_mod_cast hb.1.2
    have bz1 : (s.hi : ℝ) ≤ b.z1 := by exact_mod_cast hb.2
    simp only [Tree.clear, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ((h | h) | h) | h
    · have h' : (z1 : ℝ) < b.z0 := by exact_mod_cast h
      linarith
    · have h' : (b.z1 : ℝ) < z0 := by exact_mod_cast h
      linarith
    · exact Box.far_sound hr h hm (Box.mem_of_holdsPrism (hs.elim (Tree.holds_of_within hT.1 s)
        (Tree.holds_of_within hT.2 s)) hi)
    · exact hs.elim (fun hs => hl (Tree.ok_of_within hT.1) h.1 s hs x' y' z' hi l1 l2 l3 l4)
        (fun hs => hu (Tree.ok_of_within hT.2) h.2 s hs x' y' z' hi l1 l2 l3 l4)

/-- Two boxes that are apart along an axis: every point of the first is at least `r` from every
point of the second. -/
lemma Box.apart_sound {a c : Box} {r : Int} (hr : 0 ≤ r) (h : a.apart c r = true) {x y x' y' : ℝ}
    (ha : (a.x0 : ℝ) ≤ x ∧ x ≤ a.x1 ∧ (a.y0 : ℝ) ≤ y ∧ y ≤ a.y1)
    (hc : (c.x0 : ℝ) ≤ x' ∧ x' ≤ c.x1 ∧ (c.y0 : ℝ) ≤ y' ∧ y' ≤ c.y1) : Apart r x y x' y' := by
  simp only [Box.apart, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨a1, a2, a3, a4⟩ := ha
  obtain ⟨c1, c2, c3, c4⟩ := hc
  have hr' : (0 : ℝ) ≤ r := by exact_mod_cast hr
  have sq : ∀ {d e : ℝ}, (r : ℝ) ≤ d ∨ (r : ℝ) ≤ -d → (r : ℝ) ^ 2 ≤ d ^ 2 + e ^ 2 := by
    rintro d e (h | h) <;> nlinarith [sq_nonneg e]
  unfold Apart
  rcases h with ((h | h) | h) | h
  · have h' : (a.x1 : ℝ) + r ≤ c.x0 := by exact_mod_cast h
    exact sq (Or.inr (by linarith))
  · have h' : (c.x1 : ℝ) + r ≤ a.x0 := by exact_mod_cast h
    exact sq (Or.inl (by linarith))
  · have h' : (a.y1 : ℝ) + r ≤ c.y0 := by exact_mod_cast h
    rw [add_comm]; exact sq (Or.inr (by linarith))
  · have h' : (c.y1 : ℝ) + r ≤ a.y0 := by exact_mod_cast h
    rw [add_comm]; exact sq (Or.inl (by linarith))

/-- **A box of the plane and every prism of a tree**: every point of the box is at least `r` from
every point of every prism, at the heights `z0 .. z1`. -/
theorem Tree.clearBox_sound {a : Box} {r z0 z1 : Int} (hr : 0 ≤ r) {T : Tree}
    (hT : T.ok = true) (h : T.clearBox a r z0 z1 = true) {x y : ℝ}
    (ha : (a.x0 : ℝ) ≤ x ∧ x ≤ a.x1 ∧ (a.y0 : ℝ) ≤ y ∧ y ≤ a.y1) :
    ∀ s ∈ T.prisms, ∀ x' y' z' : ℝ, InTri s.t x' y' → (s.lo : ℝ) ≤ z' → z' ≤ s.hi →
      (z0 : ℝ) ≤ z' → z' ≤ z1 → Apart r x y x' y' := by
  induction T with
  | empty => intro s hs; simp [Tree.prisms] at hs
  | leaf s0 =>
    intro s hs x' y' z' hi l1 l2 l3 l4
    simp only [Tree.prisms, List.mem_singleton] at hs; subst hs
    simp only [Tree.clearBox, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | h
    · have h' : (z1 : ℝ) < s.lo := by exact_mod_cast h
      linarith
    · have h' : (s.hi : ℝ) < z0 := by exact_mod_cast h
      linarith
    · exact Box.apart_sound hr h ha (Box.mem_of_holdsPrism (Prism.holdsPrism_box s) hi)
  | node b l u hl hu =>
    intro s hs x' y' z' hi l1 l2 l3 l4
    simp only [Tree.ok, Bool.and_eq_true] at hT
    simp only [Tree.prisms, List.mem_append] at hs
    have hb : b.holdsPrism s = true :=
      hs.elim (Tree.holds_of_within hT.1 s) (Tree.holds_of_within hT.2 s)
    have hxy := Box.mem_of_holdsPrism hb hi
    simp only [Box.holdsPrism, Bool.and_eq_true, decide_eq_true_eq] at hb
    have bz0 : (b.z0 : ℝ) ≤ s.lo := by exact_mod_cast hb.1.2
    have bz1 : (s.hi : ℝ) ≤ b.z1 := by exact_mod_cast hb.2
    simp only [Tree.clearBox, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ((h | h) | h) | h
    · have h' : (z1 : ℝ) < b.z0 := by exact_mod_cast h
      linarith
    · have h' : (b.z1 : ℝ) < z0 := by exact_mod_cast h
      linarith
    · exact Box.apart_sound hr h ha hxy
    · exact hs.elim (fun hs => hl (Tree.ok_of_within hT.1) h.1 s hs x' y' z' hi l1 l2 l3 l4)
        (fun hs => hu (Tree.ok_of_within hT.2) h.2 s hs x' y' z' hi l1 l2 l3 l4)

end Englib.Core.Clearance
