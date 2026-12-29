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
import Mathlib.Tactic.FieldSimp

/-!
# Clearance of moves from prisms

A tool moves along a segment, or anywhere in a box. Is it never nearer than its radius to a set of
prisms (triangles of the plane between two heights), at every point of the move and of the prisms,
at the heights that matter? The prisms stand in a tree of boxes, so a move is compared with its
neighbours only.

## Main results

* `clear_sound`: the segment and one triangle.
* `Tree.clear_sound`: the segment and every prism of a tree.
* `Tree.clearQ_sound`: a quad (a segment, a box, a trapezoid) and every prism of a tree.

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

/-- A point of a tree of prisms at the moment `now`: in one of its triangles that is there
(`born < now`), between its two heights. -/
def Tree.Holds (T : Tree) (now : Nat) (x y z : ℝ) : Prop :=
  ∃ s ∈ T.prisms, s.born < now ∧ (s.lo : ℝ) ≤ z ∧ z ≤ s.hi ∧ InTri s.t x y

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
  exact Box.mem_of_holds3 h.1.1.1.1.1 h.1.1.1.1.2 h.1.1.1.2 ht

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
of every prism of the tree that is there at the moment `now`, at the heights strictly between
`z0` and `z1`. -/
theorem Tree.clear_sound {p q : Pt} {r z0 z1 : Int} {now : Nat} (hr : 0 ≤ r) {T : Tree}
    (hT : T.ok = true) (h : T.clear p q r z0 z1 now = true) {x y : ℝ} (hm : OnMove p q x y) :
    ∀ s ∈ T.prisms, s.born < now → ∀ x' y' z' : ℝ, InTri s.t x' y' → (s.lo : ℝ) ≤ z' →
      z' ≤ s.hi → (z0 : ℝ) < z' → z' < z1 → Apart r x y x' y' := by
  induction T with
  | empty => intro s hs; simp [Tree.prisms] at hs
  | leaf s0 =>
    intro s hs hn x' y' z' hi l1 l2 l3 l4
    simp only [Tree.prisms, List.mem_singleton] at hs; subst hs
    simp only [Tree.clear, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ((h | h) | h) | h
    · omega
    · have h' : (z1 : ℝ) ≤ s.lo := by exact_mod_cast h
      linarith
    · have h' : (s.hi : ℝ) ≤ z0 := by exact_mod_cast h
      linarith
    · exact Clearance.clear_sound h hm hi
  | node b l u hl hu =>
    intro s hs hn x' y' z' hi l1 l2 l3 l4
    simp only [Tree.ok, Bool.and_eq_true] at hT
    simp only [Tree.prisms, List.mem_append] at hs
    have hb : b.holdsPrism s = true :=
      hs.elim (Tree.holds_of_within hT.1 s) (Tree.holds_of_within hT.2 s)
    simp only [Box.holdsPrism, Bool.and_eq_true, decide_eq_true_eq] at hb
    have bz0 : (b.z0 : ℝ) ≤ s.lo := by exact_mod_cast hb.1.1.2
    have bz1 : (s.hi : ℝ) ≤ b.z1 := by exact_mod_cast hb.1.2
    simp only [Tree.clear, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (((h | h) | h) | h) | h
    · have := hb.2; omega
    · have h' : (z1 : ℝ) ≤ b.z0 := by exact_mod_cast h
      linarith
    · have h' : (b.z1 : ℝ) ≤ z0 := by exact_mod_cast h
      linarith
    · exact Box.far_sound hr h hm (Box.mem_of_holdsPrism (hs.elim (Tree.holds_of_within hT.1 s)
        (Tree.holds_of_within hT.2 s)) hi)
    · exact hs.elim (fun hs => hl (Tree.ok_of_within hT.1) h.1 s hs hn x' y' z' hi l1 l2 l3 l4)
        (fun hs => hu (Tree.ok_of_within hT.2) h.2 s hs hn x' y' z' hi l1 l2 l3 l4)

/-- What `Tree.collect` returns is in the tree, is there at the moment `now`, and has its heights
meeting `z0 .. z1`. -/
theorem Tree.mem_collect {x0 y0 x1 y1 z0 z1 : Int} {now : Nat} {T : Tree} {s : Prism}
    (h : s ∈ T.collect x0 y0 x1 y1 z0 z1 now) :
    s ∈ T.prisms ∧ s.born < now ∧ z0 ≤ s.hi ∧ s.lo ≤ z1 := by
  induction T with
  | empty => simp [Tree.collect] at h
  | leaf p =>
    simp only [Tree.collect] at h
    split at h
    · simp at h
    · rename_i hc
      simp only [List.mem_singleton] at h
      subst h
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
      refine ⟨by simp [Tree.prisms], by omega, by omega, by omega⟩
  | node b l u hl hu =>
    simp only [Tree.collect] at h
    split at h
    · simp at h
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨h1, h2⟩ := hl h
        exact ⟨by simp [Tree.prisms, h1], h2⟩
      · obtain ⟨h1, h2⟩ := hu h
        exact ⟨by simp [Tree.prisms, h1], h2⟩

/-- `(x, y)` is a point of the quad: a convex combination of its four points. -/
def InQuad (q : Quad) (x y : ℝ) : Prop :=
  ∃ w0 w1 w2 w3 : ℝ, 0 ≤ w0 ∧ 0 ≤ w1 ∧ 0 ≤ w2 ∧ 0 ≤ w3 ∧ w0 + w1 + w2 + w3 = 1 ∧
    x * q.d = w0 * q.x0 + w1 * q.x1 + w2 * q.x2 + w3 * q.x3 ∧
    y * q.d = w0 * q.y0 + w1 * q.y1 + w2 * q.y2 + w3 * q.y3

/-- A convex combination of four numbers, each at most `M`, is at most `M`. -/
lemma conv_le {w0 w1 w2 w3 a0 a1 a2 a3 M : ℝ} (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2)
    (h3 : 0 ≤ w3) (hs : w0 + w1 + w2 + w3 = 1) (c0 : a0 ≤ M) (c1 : a1 ≤ M) (c2 : a2 ≤ M)
    (c3 : a3 ≤ M) : w0 * a0 + w1 * a1 + w2 * a2 + w3 * a3 ≤ M := by
  have e : M * (w0 + w1 + w2 + w3) = M := by rw [hs]; ring
  nlinarith [mul_nonneg h0 (sub_nonneg.2 c0), mul_nonneg h1 (sub_nonneg.2 c1),
    mul_nonneg h2 (sub_nonneg.2 c2), mul_nonneg h3 (sub_nonneg.2 c3)]

/-- A convex combination of four numbers, each at least `m`, is at least `m`. -/
lemma le_conv {w0 w1 w2 w3 a0 a1 a2 a3 m : ℝ} (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2)
    (h3 : 0 ≤ w3) (hs : w0 + w1 + w2 + w3 = 1) (c0 : m ≤ a0) (c1 : m ≤ a1) (c2 : m ≤ a2)
    (c3 : m ≤ a3) : m ≤ w0 * a0 + w1 * a1 + w2 * a2 + w3 * a3 := by
  have e : m * (w0 + w1 + w2 + w3) = m := by rw [hs]; ring
  nlinarith [mul_nonneg h0 (sub_nonneg.2 c0), mul_nonneg h1 (sub_nonneg.2 c1),
    mul_nonneg h2 (sub_nonneg.2 c2), mul_nonneg h3 (sub_nonneg.2 c3)]

/-- One direction is enough, for a quad. -/
lemma apartQ_sound {q : Quad} {r : Int} {t : Tri} {nx ny : Int} (hd : 0 < q.d)
    (h : apartQ q r t nx ny = true) {x y x' y' : ℝ} (hq : InQuad q x y) (ht : InTri t x' y') :
    Apart r x y x' y' := by
  simp only [apartQ, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hg, hr⟩ := h
  set lo := q.low nx ny with hlo
  set hi := max (dot nx ny t.a) (max (dot nx ny t.b) (dot nx ny t.c)) with hhi
  have hd' : (0 : ℝ) < q.d := by exact_mod_cast hd
  have c0 : (lo : ℝ) ≤ nx * q.x0 + ny * q.y0 := by
    have : lo ≤ nx * q.x0 + ny * q.y0 := (min_le_left _ _).trans (min_le_left _ _)
    exact_mod_cast this
  have c1 : (lo : ℝ) ≤ nx * q.x1 + ny * q.y1 := by
    have : lo ≤ nx * q.x1 + ny * q.y1 := (min_le_left _ _).trans (min_le_right _ _)
    exact_mod_cast this
  have c2 : (lo : ℝ) ≤ nx * q.x2 + ny * q.y2 := by
    have : lo ≤ nx * q.x2 + ny * q.y2 := (min_le_right _ _).trans (min_le_left _ _)
    exact_mod_cast this
  have c3 : (lo : ℝ) ≤ nx * q.x3 + ny * q.y3 := by
    have : lo ≤ nx * q.x3 + ny * q.y3 := (min_le_right _ _).trans (min_le_right _ _)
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
  obtain ⟨w0, w1, w2, w3, h0, h1, h2, h3', hs, hx, hy⟩ := hq
  obtain ⟨u, v, w, hu, hv, hw, huvw, rfl, rfl⟩ := ht
  obtain rfl : u = 1 - v - w := by linarith
  have hX : (nx : ℝ) * (x * q.d) + ny * (y * q.d) = w0 * (nx * q.x0 + ny * q.y0) +
      w1 * (nx * q.x1 + ny * q.y1) + w2 * (nx * q.x2 + ny * q.y2) +
      w3 * (nx * q.x3 + ny * q.y3) := by rw [hx, hy]; ring
  have hlow : (lo : ℝ) ≤ nx * (x * q.d) + ny * (y * q.d) := by
    rw [hX]
    exact le_conv h0 h1 h2 h3' hs c0 c1 c2 c3
  have hTn : (nx : ℝ) * ((1 - v - w) * t.a.x + v * t.b.x + w * t.c.x) +
      ny * ((1 - v - w) * t.a.y + v * t.b.y + w * t.c.y) ≤ hi := by
    nlinarith [mul_le_mul_of_nonneg_left h3 hu, mul_le_mul_of_nonneg_left h4 hv,
      mul_le_mul_of_nonneg_left h5 hw]
  have hg' : (0 : ℝ) < (lo : ℝ) - q.d * hi := by
    have : (0 : ℝ) < ((lo - q.d * hi : Int) : ℝ) := by exact_mod_cast hg
    push_cast at this; exact this
  have hr' : (r : ℝ) * r * (nx * nx + ny * ny) * (q.d * q.d) ≤
      ((lo : ℝ) - q.d * hi) * ((lo : ℝ) - q.d * hi) := by
    have : (r : ℝ) * r * (nx * nx + ny * ny) * (q.d * q.d) ≤
        ((lo - q.d * hi : Int) : ℝ) * ((lo - q.d * hi : Int) : ℝ) := by exact_mod_cast hr
    push_cast at this; exact this
  generalize hgdef : (lo : ℝ) - q.d * hi = g at hg' hr'
  unfold Apart
  generalize hdx : (x - ((1 - v - w) * t.a.x + v * t.b.x + w * t.c.x) : ℝ) = dx
  generalize hdy : (y - ((1 - v - w) * t.a.y + v * t.b.y + w * t.c.y) : ℝ) = dy
  have hgap : g ≤ q.d * (nx * dx + ny * dy) := by
    rw [← hgdef, ← hdx, ← hdy]
    nlinarith [mul_le_mul_of_nonneg_left hTn hd'.le]
  have hpos : 0 < nx * dx + ny * dy := by
    by_contra hneg
    have hneg' := not_lt.1 hneg
    have := mul_nonpos_of_nonneg_of_nonpos hd'.le hneg'
    linarith
  have hcs : (nx * dx + ny * dy) ^ 2 ≤ (nx * nx + ny * ny) * (dx ^ 2 + dy ^ 2) := by
    calc (nx * dx + ny * dy) ^ 2
        = (nx * nx + ny * ny) * (dx ^ 2 + dy ^ 2) - (nx * dy - ny * dx) ^ 2 := by ring
      _ ≤ (nx * nx + ny * ny) * (dx ^ 2 + dy ^ 2) := sub_le_self _ (sq_nonneg _)
  have f2 : g * g ≤ (q.d * (nx * dx + ny * dy)) * (q.d * (nx * dx + ny * dy)) :=
    mul_self_le_mul_self hg'.le hgap
  have f3 : (q.d * (nx * dx + ny * dy)) * (q.d * (nx * dx + ny * dy)) ≤
      (q.d * q.d) * ((nx * nx + ny * ny) * (dx ^ 2 + dy ^ 2)) := by
    calc (q.d * (nx * dx + ny * dy)) * (q.d * (nx * dx + ny * dy))
        = (q.d * q.d) * (nx * dx + ny * dy) ^ 2 := by ring
      _ ≤ (q.d * q.d) * ((nx * nx + ny * ny) * (dx ^ 2 + dy ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (mul_self_nonneg _)
  have hn : (0 : ℝ) < nx * nx + ny * ny := by
    rcases (add_nonneg (mul_self_nonneg (nx : ℝ)) (mul_self_nonneg (ny : ℝ))).eq_or_lt with h | h
    · have hx0 : (nx : ℝ) = 0 :=
        mul_self_eq_zero.1 (by linarith [mul_self_nonneg (nx : ℝ), mul_self_nonneg (ny : ℝ)])
      have hy0 : (ny : ℝ) = 0 :=
        mul_self_eq_zero.1 (by linarith [mul_self_nonneg (nx : ℝ), mul_self_nonneg (ny : ℝ)])
      rw [hx0, hy0] at hpos; linarith
    · exact h
  have hdd : (0 : ℝ) < (nx * nx + ny * ny) * (q.d * q.d) := mul_pos hn (mul_pos hd' hd')
  have chain : (r : ℝ) * r * (nx * nx + ny * ny) * (q.d * q.d) ≤
      (q.d * q.d) * ((nx * nx + ny * ny) * (dx ^ 2 + dy ^ 2)) := le_trans hr' (le_trans f2 f3)
  have key : (r : ℝ) ^ 2 * ((nx * nx + ny * ny) * (q.d * q.d)) ≤
      (dx ^ 2 + dy ^ 2) * ((nx * nx + ny * ny) * (q.d * q.d)) := by
    calc (r : ℝ) ^ 2 * ((nx * nx + ny * ny) * (q.d * q.d))
        = (r : ℝ) * r * (nx * nx + ny * ny) * (q.d * q.d) := by ring
      _ ≤ (q.d * q.d) * ((nx * nx + ny * ny) * (dx ^ 2 + dy ^ 2)) := chain
      _ = (dx ^ 2 + dy ^ 2) * ((nx * nx + ny * ny) * (q.d * q.d)) := by ring
  exact le_of_mul_le_mul_right key hdd

/-- **A quad and a triangle**: every point of the quad is at least `r` from every point of the
triangle. -/
theorem clearQ_sound {q : Quad} {r : Int} {t : Tri} (hd : 0 < q.d) (h : clearQ q r t = true)
    {x y x' y' : ℝ} (hq : InQuad q x y) (ht : InTri t x' y') : Apart r x y x' y' := by
  unfold clearQ at h
  rw [List.any_eq_true] at h
  obtain ⟨n, -, hn⟩ := h
  exact apartQ_sound hd hn hq ht

/-- A box that is apart from a quad along an axis: every point of the quad is at least `r` from
every point of the box. -/
lemma Box.apartQ_sound {b : Box} {q : Quad} {r : Int} (hd : 0 < q.d) (hr : 0 ≤ r)
    (h : b.apartQ q r = true) {x y x' y' : ℝ} (hq : InQuad q x y)
    (hb : (b.x0 : ℝ) ≤ x' ∧ x' ≤ b.x1 ∧ (b.y0 : ℝ) ≤ y' ∧ y' ≤ b.y1) : Apart r x y x' y' := by
  simp only [Box.apartQ, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨w0, w1, w2, w3, h0, h1, h2, h3, hs, hx, hy⟩ := hq
  obtain ⟨b1, b2, b3, b4⟩ := hb
  have hd' : (0 : ℝ) < q.d := by exact_mod_cast hd
  have hr' : (0 : ℝ) ≤ r := by exact_mod_cast hr
  have sq : ∀ {d e : ℝ}, (r : ℝ) ≤ d ∨ (r : ℝ) ≤ -d → (r : ℝ) ^ 2 ≤ d ^ 2 + e ^ 2 := by
    rintro d e (h | h) <;> nlinarith [sq_nonneg e]
  -- the coordinates of the quad lie between its smallest and its largest
  have mx : x * q.d ≤ ((max (max q.x0 q.x1) (max q.x2 q.x3) : Int) : ℝ) ∧
      ((min (min q.x0 q.x1) (min q.x2 q.x3) : Int) : ℝ) ≤ x * q.d := by
    have a0 : (q.x0 : ℝ) ≤ ((max (max q.x0 q.x1) (max q.x2 q.x3) : Int) : ℝ) := by
      exact_mod_cast (le_max_left _ _).trans (le_max_left _ _)
    have a1 : (q.x1 : ℝ) ≤ ((max (max q.x0 q.x1) (max q.x2 q.x3) : Int) : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans (le_max_left _ _)
    have a2 : (q.x2 : ℝ) ≤ ((max (max q.x0 q.x1) (max q.x2 q.x3) : Int) : ℝ) := by
      exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)
    have a3 : (q.x3 : ℝ) ≤ ((max (max q.x0 q.x1) (max q.x2 q.x3) : Int) : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans (le_max_right _ _)
    have b0 : ((min (min q.x0 q.x1) (min q.x2 q.x3) : Int) : ℝ) ≤ q.x0 := by
      exact_mod_cast (min_le_left _ _).trans (min_le_left _ _)
    have b1' : ((min (min q.x0 q.x1) (min q.x2 q.x3) : Int) : ℝ) ≤ q.x1 := by
      exact_mod_cast (min_le_left _ _).trans (min_le_right _ _)
    have b2' : ((min (min q.x0 q.x1) (min q.x2 q.x3) : Int) : ℝ) ≤ q.x2 := by
      exact_mod_cast (min_le_right _ _).trans (min_le_left _ _)
    have b3' : ((min (min q.x0 q.x1) (min q.x2 q.x3) : Int) : ℝ) ≤ q.x3 := by
      exact_mod_cast (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by rw [hx]; exact conv_le h0 h1 h2 h3 hs a0 a1 a2 a3,
      by rw [hx]; exact le_conv h0 h1 h2 h3 hs b0 b1' b2' b3'⟩
  have my : y * q.d ≤ ((max (max q.y0 q.y1) (max q.y2 q.y3) : Int) : ℝ) ∧
      ((min (min q.y0 q.y1) (min q.y2 q.y3) : Int) : ℝ) ≤ y * q.d := by
    have a0 : (q.y0 : ℝ) ≤ ((max (max q.y0 q.y1) (max q.y2 q.y3) : Int) : ℝ) := by
      exact_mod_cast (le_max_left _ _).trans (le_max_left _ _)
    have a1 : (q.y1 : ℝ) ≤ ((max (max q.y0 q.y1) (max q.y2 q.y3) : Int) : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans (le_max_left _ _)
    have a2 : (q.y2 : ℝ) ≤ ((max (max q.y0 q.y1) (max q.y2 q.y3) : Int) : ℝ) := by
      exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)
    have a3 : (q.y3 : ℝ) ≤ ((max (max q.y0 q.y1) (max q.y2 q.y3) : Int) : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans (le_max_right _ _)
    have b0 : ((min (min q.y0 q.y1) (min q.y2 q.y3) : Int) : ℝ) ≤ q.y0 := by
      exact_mod_cast (min_le_left _ _).trans (min_le_left _ _)
    have b1' : ((min (min q.y0 q.y1) (min q.y2 q.y3) : Int) : ℝ) ≤ q.y1 := by
      exact_mod_cast (min_le_left _ _).trans (min_le_right _ _)
    have b2' : ((min (min q.y0 q.y1) (min q.y2 q.y3) : Int) : ℝ) ≤ q.y2 := by
      exact_mod_cast (min_le_right _ _).trans (min_le_left _ _)
    have b3' : ((min (min q.y0 q.y1) (min q.y2 q.y3) : Int) : ℝ) ≤ q.y3 := by
      exact_mod_cast (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by rw [hy]; exact conv_le h0 h1 h2 h3 hs a0 a1 a2 a3,
      by rw [hy]; exact le_conv h0 h1 h2 h3 hs b0 b1' b2' b3'⟩
  unfold Apart
  rcases h with ((h | h) | h) | h
  · have h' : ((max (max q.x0 q.x1) (max q.x2 q.x3) : Int) : ℝ) + r * q.d ≤ b.x0 * q.d := by
      exact_mod_cast h
    have hm : q.d * (x - x') ≤ q.d * (-r) := by
      nlinarith [mul_le_mul_of_nonneg_left b1 hd'.le]
    have : x - x' ≤ -r := le_of_mul_le_mul_left hm hd'
    exact sq (Or.inr (by linarith))
  · have h' : (b.x1 : ℝ) * q.d + r * q.d ≤ ((min (min q.x0 q.x1) (min q.x2 q.x3) : Int) : ℝ) := by
      exact_mod_cast h
    have hm : q.d * r ≤ q.d * (x - x') := by
      nlinarith [mul_le_mul_of_nonneg_left b2 hd'.le]
    have : r ≤ x - x' := le_of_mul_le_mul_left hm hd'
    exact sq (Or.inl (by linarith))
  · have h' : ((max (max q.y0 q.y1) (max q.y2 q.y3) : Int) : ℝ) + r * q.d ≤ b.y0 * q.d := by
      exact_mod_cast h
    have hm : q.d * (y - y') ≤ q.d * (-r) := by
      nlinarith [mul_le_mul_of_nonneg_left b3 hd'.le]
    have : y - y' ≤ -r := le_of_mul_le_mul_left hm hd'
    rw [add_comm]; exact sq (Or.inr (by linarith))
  · have h' : (b.y1 : ℝ) * q.d + r * q.d ≤ ((min (min q.y0 q.y1) (min q.y2 q.y3) : Int) : ℝ) := by
      exact_mod_cast h
    have hm : q.d * r ≤ q.d * (y - y') := by
      nlinarith [mul_le_mul_of_nonneg_left b4 hd'.le]
    have : r ≤ y - y' := le_of_mul_le_mul_left hm hd'
    rw [add_comm]; exact sq (Or.inl (by linarith))

/-- **A quad and every prism of a tree**: every point of the quad is at least `r` from every point
of every prism of the tree that is there at the moment `now`, at the heights strictly between `z0`
and `z1`. -/
theorem Tree.clearQ_sound {q : Quad} {r z0 z1 : Int} {now : Nat} (hd : 0 < q.d) (hr : 0 ≤ r)
    {T : Tree} (hT : T.ok = true) (h : T.clearQ q r z0 z1 now = true) {x y : ℝ}
    (hq : InQuad q x y) :
    ∀ s ∈ T.prisms, s.born < now → ∀ x' y' z' : ℝ, InTri s.t x' y' → (s.lo : ℝ) ≤ z' →
      z' ≤ s.hi → (z0 : ℝ) < z' → z' < z1 → Apart r x y x' y' := by
  induction T with
  | empty => intro s hs; simp [Tree.prisms] at hs
  | leaf s0 =>
    intro s hs hn x' y' z' hi l1 l2 l3 l4
    simp only [Tree.prisms, List.mem_singleton] at hs; subst hs
    simp only [Tree.clearQ, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ((h | h) | h) | h
    · omega
    · have h' : (z1 : ℝ) ≤ s.lo := by exact_mod_cast h
      linarith
    · have h' : (s.hi : ℝ) ≤ z0 := by exact_mod_cast h
      linarith
    · exact Clearance.clearQ_sound hd h hq hi
  | node b l u hl hu =>
    intro s hs hn x' y' z' hi l1 l2 l3 l4
    simp only [Tree.ok, Bool.and_eq_true] at hT
    simp only [Tree.prisms, List.mem_append] at hs
    have hb : b.holdsPrism s = true :=
      hs.elim (Tree.holds_of_within hT.1 s) (Tree.holds_of_within hT.2 s)
    have hxy := Box.mem_of_holdsPrism hb hi
    simp only [Box.holdsPrism, Bool.and_eq_true, decide_eq_true_eq] at hb
    have bz0 : (b.z0 : ℝ) ≤ s.lo := by exact_mod_cast hb.1.1.2
    have bz1 : (s.hi : ℝ) ≤ b.z1 := by exact_mod_cast hb.1.2
    simp only [Tree.clearQ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (((h | h) | h) | h) | h
    · have := hb.2; omega
    · have h' : (z1 : ℝ) ≤ b.z0 := by exact_mod_cast h
      linarith
    · have h' : (b.z1 : ℝ) ≤ z0 := by exact_mod_cast h
      linarith
    · exact Box.apartQ_sound hd hr h hq hxy
    · exact hs.elim (fun hs => hl (Tree.ok_of_within hT.1) h.1 s hs hn x' y' z' hi l1 l2 l3 l4)
        (fun hs => hu (Tree.ok_of_within hT.2) h.2 s hs hn x' y' z' hi l1 l2 l3 l4)

/-- A number between two others is a point on the line between them. -/
lemma exists_lerp {a b x : ℝ} (h0 : a ≤ x) (h1 : x ≤ b) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ x = (1 - l) * a + l * b := by
  by_cases hab : a = b
  · refine ⟨0, le_refl _, by norm_num, ?_⟩
    have : x = a := by linarith
    rw [this]; ring
  · have hlt : a < b := lt_of_le_of_ne (le_trans h0 h1) hab
    refine ⟨(x - a) / (b - a), div_nonneg (by linarith) (by linarith), ?_, ?_⟩
    · rw [div_le_one (by linarith)]; linarith
    · field_simp; ring

/-- The rectangle of two corners, as a quad. -/
def Quad.rect (x0 y0 x1 y1 : Int) : Quad := ⟨1, x0, y0, x1, y0, x1, y1, x0, y1⟩

/-- Every point of a rectangle is in its quad. -/
lemma InQuad.of_rect {x0 y0 x1 y1 : Int} {x y : ℝ} (h1 : (x0 : ℝ) ≤ x) (h2 : x ≤ x1)
    (h3 : (y0 : ℝ) ≤ y) (h4 : y ≤ y1) : InQuad (Quad.rect x0 y0 x1 y1) x y := by
  obtain ⟨l, hl0, hl1, hx⟩ := exists_lerp h1 h2
  obtain ⟨k, hk0, hk1, hy⟩ := exists_lerp h3 h4
  refine ⟨(1 - l) * (1 - k), l * (1 - k), l * k, (1 - l) * k, mul_nonneg (by linarith)
    (by linarith), mul_nonneg hl0 (by linarith), mul_nonneg hl0 hk0, mul_nonneg (by linarith) hk0,
    by ring, ?_, ?_⟩
  · simp only [Quad.rect]; push_cast; rw [hx]; ring
  · simp only [Quad.rect]; push_cast; rw [hy]; ring

end Englib.Core.Clearance
