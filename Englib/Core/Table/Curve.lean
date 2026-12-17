/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Table.Curve.Defs
public import Englib.Core.ListChain
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.Piecewise
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Tables read on smooth curves

A curve table is a list of points `(x, y, d)` with increasing `x`: at `x` the curve has the value
`y` and the slope `d`. Between two points the value is read on the cubic curve that has the right
values and slopes at both ends (cubic Hermite interpolation). The curve is smooth: it has no
corners at the points, unlike a table read on straight lines.

The slopes are part of the data. A designer copies them from a chart, or a solver computes them
(for example so that the curve never overshoots its points). Any slopes give a correct check;
they only change the curve.

Each piece of curve is written with four control values `c₀ … c₃` (its Bernstein form). The curve
always lies between the smallest and the largest control value. To bound the curve on a part
`[a, b]` of a piece, the control values of that part are computed exactly (by blossoming), so the
bound gets tight as `[a, b]` gets small.

## Main definitions

* `Curve.interp pts t`: the value at `t` (below the first point the first piece goes on, above
  the last point the last value is kept).
* `Curve.rangeLo pts a b`, `Curve.rangeHi pts a b`: bounds of the value on `[a, b]`.
* `Curve.dLo`, `Curve.dHi`: bounds of the slope on a piece.

## Main statements

* `Curve.mem_range`: **for every `t` in `[a, b]`, the value lies between `rangeLo` and
  `rangeHi`**.
* `Curve.chord_bounds`: **inside the table, the value rises by between `m` and `M` per unit, when
  every piece's slope bounds lie between `m` and `M`**.
* `Curve.continuous_interp`: **the curve is continuous**.

## Tags

table, cubic Hermite interpolation, spline, Bernstein polynomial, blossom, data

## Summary

- Contents: tables read on smooth curves (cubic Hermite)
- Results: **on any range, the curve lies between the lowest and highest control value of the part
  read; its slope between those of its control polygon**
-/

@[expose] public section

universe u

namespace Englib

namespace Curve

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- The `x` of the points increase strictly. -/
def Sorted (pts : List Pt) : Prop := pts.IsChain fun p q => p.1 < q.1

instance (pts : List Pt) : Decidable (Sorted pts) := by unfold Sorted; infer_instance

/-- The checker's `SortedQ` (over `ℚ`, in `Defs`, written by hand) is `Sorted`. -/
theorem SortedQ_eq (pts : List Pt) : SortedQ pts = Sorted pts :=
  propext (isChainB_iff (fun p q : Pt => p.1 < q.1) pts)

/-- A cubic in Bernstein form with control values `c₀ … c₃`, at `s` (`s` from 0 to 1 runs
along the piece). -/
def bern (c0 c1 c2 c3 s : F) : F :=
  c0 * (1 - s) ^ 3 + 3 * c1 * s * (1 - s) ^ 2 + 3 * c2 * s ^ 2 * (1 - s) + c3 * s ^ 3

/-- The checker's `bernQ` (over `ℚ`, in `Defs`) is `bern`. -/
theorem bernQ_eq (c0 c1 c2 c3 s : ℚ) :
    bernQ c0 c1 c2 c3 s = bern c0 c1 c2 c3 s := rfl

/-- The blossom of the cubic: `bern c s = blossom c s s s`, and the control values of the part of
the cubic between `s = a` and `s = b` are `blossom` at `(a, a, a)`, `(a, a, b)`, `(a, b, b)` and
`(b, b, b)`. -/
def blossom (c0 c1 c2 c3 a b c : F) : F :=
  c0 * (1 - a) * (1 - b) * (1 - c) +
    c1 * (a * (1 - b) * (1 - c) + (1 - a) * b * (1 - c) + (1 - a) * (1 - b) * c) +
    c2 * (a * b * (1 - c) + a * (1 - b) * c + (1 - a) * b * c) + c3 * a * b * c

/-- The checker's `blossomQ` (over `ℚ`, in `Defs`) is `blossom`. -/
theorem blossomQ_eq (c0 c1 c2 c3 a b c : ℚ) :
    blossomQ c0 c1 c2 c3 a b c = blossom c0 c1 c2 c3 a b c := rfl

/-- Where `t` is along the piece from `p` to `q` (0 at `p`, 1 at `q`). -/
def frac (p q : Pt) (t : F) : F := (t - p.1) / (q.1 - p.1)

/-- The checker's `fracQ` (over `ℚ`, in `Defs`) is `frac`. -/
theorem fracQ_eq (p q : Pt) (t : ℚ) :
    fracQ p q t = frac p q t := rfl

/-- The piece of curve from `p` to `q`, at `t`. -/
def seg (p q : Pt) (t : F) : F := bern (c0 p : F) (c1 p q) (c2 p q) (c3 q) (frac p q t)

/-- The checker's `segQ` (over `ℚ`, in `Defs`) is `seg`. -/
theorem segQ_eq (p q : Pt) (t : ℚ) :
    segQ p q t = seg p q t := by simp only [segQ, seg, bernQ_eq, fracQ_eq]; rfl

/-- A control value of the part `[a, b]` of the piece, at the blossom arguments chosen by
`i` (0 to 3 copies of `b`). -/
def part (p q : Pt) (a b : F) (i : ℕ) : F :=
  let sa := frac p q a
  let sb := frac p q b
  match i with
  | 0 => blossom (c0 p : F) (c1 p q) (c2 p q) (c3 q) sa sa sa
  | 1 => blossom (c0 p : F) (c1 p q) (c2 p q) (c3 q) sa sa sb
  | 2 => blossom (c0 p : F) (c1 p q) (c2 p q) (c3 q) sa sb sb
  | _ => blossom (c0 p : F) (c1 p q) (c2 p q) (c3 q) sb sb sb

/-- The checker's `partQ` (over `ℚ`, in `Defs`) is `part`. -/
theorem partQ_eq (p q : Pt) (a b : ℚ) (i : ℕ) :
    partQ p q a b i = part p q a b i := by simp only [partQ, part, blossomQ_eq, fracQ_eq]; rfl

/-- Lowest control value of the part `[a, b]` of the piece: the piece is never lower there. -/
def segLo (p q : Pt) (a b : F) : F :=
  min (min (part p q a b 0) (part p q a b 1)) (min (part p q a b 2) (part p q a b 3))

/-- The checker's `segLoQ` (over `ℚ`, in `Defs`) is `segLo`. -/
theorem segLoQ_eq (p q : Pt) (a b : ℚ) :
    segLoQ p q a b = segLo p q a b := by simp only [segLoQ, segLo, partQ_eq]

/-- Highest control value of the part `[a, b]` of the piece: the piece is never higher there. -/
def segHi (p q : Pt) (a b : F) : F :=
  max (max (part p q a b 0) (part p q a b 1)) (max (part p q a b 2) (part p q a b 3))

/-- The checker's `segHiQ` (over `ℚ`, in `Defs`) is `segHi`. -/
theorem segHiQ_eq (p q : Pt) (a b : ℚ) :
    segHiQ p q a b = segHi p q a b := by simp only [segHiQ, segHi, partQ_eq]

/-- The value of the curve table at `t`. -/
def interp : List Pt → F → F
  | [], _ => 0
  | [p], _ => p.2.1
  | p :: q :: rest, t => if t ≤ q.1 then seg p q t else interp (q :: rest) t

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
/-- The checker's `interpQ` (over `ℚ`, in `Defs`) is `interp`. -/
theorem interpQ_eq (a0 : List Pt) (a1 : ℚ) :
    interpQ a0 a1 = interp a0 a1 := by
  fun_induction interpQ a0 a1 <;>
    simp +zetaDelta only [interpQ, interp, segQ_eq, Rat.cast_id, *] <;>
    (try split_ifs) <;>
    first | rfl | (exfalso; linarith) | simp_all

/-- A lower bound of the value on `[a, b]`. -/
def rangeLo : List Pt → F → F → F
  | [], _, _ => 0
  | [p], _, _ => p.2.1
  | p :: q :: rest, a, b =>
    if b ≤ q.1 then segLo p q a b
    else if q.1 ≤ a then rangeLo (q :: rest) a b
    else min (segLo p q a q.1) (rangeLo (q :: rest) q.1 b)

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
/-- The checker's `rangeLoQ` (over `ℚ`, in `Defs`) is `rangeLo`. -/
theorem rangeLoQ_eq (a0 : List Pt) (a1 : ℚ) (a2 : ℚ) :
    rangeLoQ a0 a1 a2 = rangeLo a0 a1 a2 := by
  fun_induction rangeLoQ a0 a1 a2 <;>
    simp +zetaDelta only [rangeLoQ, rangeLo, segLoQ_eq, Rat.cast_id, *] <;>
    (try split_ifs) <;>
    first | rfl | (exfalso; linarith) | simp_all

/-- An upper bound of the value on `[a, b]`. -/
def rangeHi : List Pt → F → F → F
  | [], _, _ => 0
  | [p], _, _ => p.2.1
  | p :: q :: rest, a, b =>
    if b ≤ q.1 then segHi p q a b
    else if q.1 ≤ a then rangeHi (q :: rest) a b
    else max (segHi p q a q.1) (rangeHi (q :: rest) q.1 b)

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
/-- The checker's `rangeHiQ` (over `ℚ`, in `Defs`) is `rangeHi`. -/
theorem rangeHiQ_eq (a0 : List Pt) (a1 : ℚ) (a2 : ℚ) :
    rangeHiQ a0 a1 a2 = rangeHi a0 a1 a2 := by
  fun_induction rangeHiQ a0 a1 a2 <;>
    simp +zetaDelta only [rangeHiQ, rangeHi, segHiQ_eq, Rat.cast_id, *] <;>
    (try split_ifs) <;>
    first | rfl | (exfalso; linarith) | simp_all

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Moving the cubic's variable to the part from `a` to `b`: the same cubic, with the part's
control values. -/
lemma bern_blossom (c0 c1 c2 c3 a b σ : F) :
    bern c0 c1 c2 c3 (a + σ * (b - a)) =
      bern (blossom c0 c1 c2 c3 a a a) (blossom c0 c1 c2 c3 a a b) (blossom c0 c1 c2 c3 a b b)
        (blossom c0 c1 c2 c3 b b b) σ := by
  simp only [bern, blossom]
  ring

/-- **A cubic in Bernstein form lies between its smallest and largest control value**, for `σ`
from 0 to 1. -/
lemma bern_between (b0 b1 b2 b3 : F) {σ : F} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    min (min b0 b1) (min b2 b3) ≤ bern b0 b1 b2 b3 σ ∧
      bern b0 b1 b2 b3 σ ≤ max (max b0 b1) (max b2 b3) := by
  have w0 : 0 ≤ (1 - σ) ^ 3 := pow_nonneg (by linarith) 3
  have w1 : 0 ≤ 3 * σ * (1 - σ) ^ 2 := by positivity
  have w2 : 0 ≤ 3 * σ ^ 2 * (1 - σ) := mul_nonneg (by positivity) (by linarith)
  have w3 : 0 ≤ σ ^ 3 := pow_nonneg h0 3
  have hs : (1 - σ) ^ 3 + 3 * σ * (1 - σ) ^ 2 + 3 * σ ^ 2 * (1 - σ) + σ ^ 3 = 1 := by ring
  set m := min (min b0 b1) (min b2 b3)
  set M := max (max b0 b1) (max b2 b3)
  have m0 : m ≤ b0 := (min_le_left _ _).trans (min_le_left _ _)
  have m1 : m ≤ b1 := (min_le_left _ _).trans (min_le_right _ _)
  have m2 : m ≤ b2 := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : m ≤ b3 := (min_le_right _ _).trans (min_le_right _ _)
  have M0 : b0 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have M1 : b1 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have M2 : b2 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have M3 : b3 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have e : bern b0 b1 b2 b3 σ = b0 * (1 - σ) ^ 3 + b1 * (3 * σ * (1 - σ) ^ 2) +
      b2 * (3 * σ ^ 2 * (1 - σ)) + b3 * σ ^ 3 := by simp only [bern]; ring
  rw [e]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right m0 w0, mul_le_mul_of_nonneg_right m1 w1,
      mul_le_mul_of_nonneg_right m2 w2, mul_le_mul_of_nonneg_right m3 w3]
  · nlinarith [mul_le_mul_of_nonneg_right M0 w0, mul_le_mul_of_nonneg_right M1 w1,
      mul_le_mul_of_nonneg_right M2 w2, mul_le_mul_of_nonneg_right M3 w3]

/-- **On `[a, b]` a piece lies between `segLo` and `segHi`.** -/
lemma seg_between (p q : Pt) (hpq : p.1 < q.1) {a b t : F} (ha : a ≤ t) (hb : t ≤ b) :
    segLo p q a b ≤ seg p q t ∧ seg p q t ≤ segHi p q a b := by
  have hd : (0 : F) < q.1 - p.1 := sub_pos.2 (by exact_mod_cast hpq)
  -- Where `t` is along `[a, b]` (any value if `a = b`).
  obtain ⟨σ, hσ0, hσ1, hσ⟩ : ∃ σ : F, 0 ≤ σ ∧ σ ≤ 1 ∧
      frac p q t = frac p q a + σ * (frac p q b - frac p q a) := by
    rcases (ha.trans hb).eq_or_lt with hab | hab
    · refine ⟨0, le_rfl, zero_le_one, ?_⟩
      have : t = a := le_antisymm (hab ▸ hb) ha
      rw [this]; ring
    · refine ⟨(t - a) / (b - a), div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith), ?_⟩
      simp only [frac]
      field_simp
      ring
  have e : seg p q t = bern (part p q a b 0) (part p q a b 1) (part p q a b 2)
      (part p q a b 3) σ := by
    simp only [seg, hσ, part]
    exact bern_blossom _ _ _ _ _ _ σ
  rw [e]
  exact bern_between _ _ _ _ hσ0 hσ1

lemma seg_right (p q : Pt) (h : p.1 ≠ q.1) : seg p q (q.1 : F) = q.2.1 := by
  have : (q.1 : F) - p.1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (Ne.symm h))
  simp only [seg, frac, div_self this, bern, c3]
  ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
lemma seg_left (p q : Pt) : seg p q (p.1 : F) = p.2.1 := by
  simp only [seg, frac, sub_self, zero_div, bern, c0]
  ring

/-- At its first point, a sorted curve table gives its first value. -/
lemma interp_head (p : Pt) (rest : List Pt) (h : Sorted (p :: rest)) :
    interp (p :: rest) (p.1 : F) = p.2.1 := by
  match rest, h with
  | [], _ => rfl
  | q :: rest, h =>
    have hpq : p.1 < q.1 := (List.isChain_cons_cons.1 h).1
    have hle : (p.1 : F) ≤ q.1 := by exact_mod_cast hpq.le
    simp only [interp, hle, ↓reduceIte]
    exact seg_left p q

/-- **For every `t` in `[a, b]`, the value lies between `rangeLo` and `rangeHi`.** -/
theorem mem_range : ∀ (pts : List Pt), Sorted pts → ∀ {a b t : F}, a ≤ t → t ≤ b →
    rangeLo pts a b ≤ interp pts t ∧ interp pts t ≤ rangeHi pts a b
  | [], _, _, _, _, _, _ => by simp [rangeLo, rangeHi, interp]
  | [p], _, _, _, _, _, _ => by simp [rangeLo, rangeHi, interp]
  | p :: q :: rest, hs, a, b, t, ha, hb => by
    have hpq : p.1 < q.1 := (List.isChain_cons_cons.1 hs).1
    have hs' : Sorted (q :: rest) := (List.isChain_cons_cons.1 hs).2
    have hne : p.1 ≠ q.1 := hpq.ne
    have hq := interp_head (F := F) q rest hs'
    have tail_eq : ∀ s : F, (q.1 : F) ≤ s → interp (p :: q :: rest) s = interp (q :: rest) s := by
      intro s hs
      simp only [interp]
      split_ifs with h
      · have : s = q.1 := le_antisymm h hs
        rw [this, seg_right _ _ hne, hq]
      · rfl
    simp only [rangeLo, rangeHi]
    split_ifs with h1 h2
    · have ht : t ≤ q.1 := hb.trans h1
      simp only [interp, ht, ↓reduceIte]
      exact seg_between p q hpq ha hb
    · rw [tail_eq t (h2.trans ha)]
      exact mem_range (q :: rest) hs' ha hb
    · rw [not_le] at h1 h2
      rcases le_total t q.1 with ht | ht
      · simp only [interp, ht, ↓reduceIte]
        have := seg_between p q hpq ha ht
        exact ⟨(min_le_left _ _).trans this.1, this.2.trans (le_max_left _ _)⟩
      · rw [tail_eq t ht]
        have hr := mem_range (q :: rest) hs' (a := (q.1 : F)) (b := b) ht hb
        exact ⟨(min_le_right _ _).trans hr.1, hr.2.trans (le_max_right _ _)⟩

/-! ### Slopes -/

/-- The quadratic blossom of the control-polygon slopes: an average of them when `a` and `b` are
between 0 and 1. -/
def qb (e0 e1 e2 a b : F) : F :=
  e0 * (1 - a) * (1 - b) + e1 * (a * (1 - b) + (1 - a) * b) + e2 * a * b

/-- The checker's `qbQ` (over `ℚ`, in `Defs`) is `qb`. -/
theorem qbQ_eq (e0 e1 e2 a b : ℚ) :
    qbQ e0 e1 e2 a b = qb e0 e1 e2 a b := rfl

lemma qb_between (e0 e1 e2 : F) {a b : F} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) :
    min e0 (min e1 e2) ≤ qb e0 e1 e2 a b ∧ qb e0 e1 e2 a b ≤ max e0 (max e1 e2) := by
  have w0 : 0 ≤ (1 - a) * (1 - b) := mul_nonneg (by linarith) (by linarith)
  have w1 : 0 ≤ a * (1 - b) + (1 - a) * b :=
    add_nonneg (mul_nonneg ha0 (by linarith)) (mul_nonneg (by linarith) hb0)
  have w2 : 0 ≤ a * b := mul_nonneg ha0 hb0
  set m := min e0 (min e1 e2)
  set M := max e0 (max e1 e2)
  have m0 : m ≤ e0 := min_le_left _ _
  have m1 : m ≤ e1 := (min_le_right _ _).trans (min_le_left _ _)
  have m2 : m ≤ e2 := (min_le_right _ _).trans (min_le_right _ _)
  have M0 : e0 ≤ M := le_max_left _ _
  have M1 : e1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have M2 : e2 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have e : qb e0 e1 e2 a b = e0 * ((1 - a) * (1 - b)) + e1 * (a * (1 - b) + (1 - a) * b) +
      e2 * (a * b) := by simp only [qb]; ring
  have hs : (1 - a) * (1 - b) + (a * (1 - b) + (1 - a) * b) + a * b = 1 := by ring
  rw [e]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right m0 w0, mul_le_mul_of_nonneg_right m1 w1,
      mul_le_mul_of_nonneg_right m2 w2]
  · nlinarith [mul_le_mul_of_nonneg_right M0 w0, mul_le_mul_of_nonneg_right M1 w1,
      mul_le_mul_of_nonneg_right M2 w2]

/-- **On one piece, the value rises by between `dLo` and `dHi` per unit.** -/
lemma seg_sub (p q : Pt) (hpq : p.1 < q.1) {u v : F} (hu : (p.1 : F) ≤ u) (huv : u ≤ v)
    (hv : v ≤ q.1) :
    (dLo p q : F) * (v - u) ≤ seg p q v - seg p q u ∧
      seg p q v - seg p q u ≤ (dHi p q : F) * (v - u) := by
  have hd : (0 : F) < q.1 - p.1 := sub_pos.2 (by exact_mod_cast hpq)
  set su := frac p q u
  set sv := frac p q v
  have hsu0 : 0 ≤ su := div_nonneg (by linarith) hd.le
  have hsu1 : su ≤ 1 := (div_le_one hd).2 (by linarith)
  have hsv0 : 0 ≤ sv := div_nonneg (by linarith) hd.le
  have hsv1 : sv ≤ 1 := (div_le_one hd).2 (by linarith)
  set e0 : F := ((dj p q 0 : ℚ) : F)
  set e1 : F := ((dj p q 1 : ℚ) : F)
  set e2 : F := ((dj p q 2 : ℚ) : F)
  -- The change telescopes through the blossom: three averages of the slopes, times `v − u`.
  have key : seg p q v - seg p q u =
      (v - u) * ((qb e0 e1 e2 sv sv + qb e0 e1 e2 su sv + qb e0 e1 e2 su su) / 3) := by
    have hsv : sv - su = (v - u) / (q.1 - p.1) := by
      simp only [sv, su, frac]; field_simp; ring
    have hv' : v - u = (sv - su) * (q.1 - p.1) := by
      rw [hsv]; field_simp
    simp only [seg, bern, qb, e0, e1, e2, dj, c0, c1, c2, c3]
    rw [hv']
    push_cast
    field_simp
    ring
  have hA := qb_between e0 e1 e2 hsv0 hsv1 hsv0 hsv1
  have hB := qb_between e0 e1 e2 hsu0 hsu1 hsv0 hsv1
  have hC := qb_between e0 e1 e2 hsu0 hsu1 hsu0 hsu1
  have hlo : (dLo p q : F) = min e0 (min e1 e2) := by simp [dLo, e0, e1, e2]
  have hhi : (dHi p q : F) = max e0 (max e1 e2) := by simp [dHi, e0, e1, e2]
  have hw : 0 ≤ v - u := sub_nonneg.2 huv
  rw [key, hlo, hhi]
  constructor
  · have : min e0 (min e1 e2) ≤
        (qb e0 e1 e2 sv sv + qb e0 e1 e2 su sv + qb e0 e1 e2 su su) / 3 := by linarith
    nlinarith
  · have : (qb e0 e1 e2 sv sv + qb e0 e1 e2 su sv + qb e0 e1 e2 su su) / 3 ≤
        max e0 (max e1 e2) := by linarith
    nlinarith

/-! ### Slopes on a part of the table -/

/-- **How much a cubic in Bernstein form changes** between `su` and `sv`: the change times three
averages of the slopes `eⱼ = 3 (bⱼ₊₁ − bⱼ)` of its control values, divided by 3. -/
lemma bern_sub (b0 b1 b2 b3 su sv : F) :
    bern b0 b1 b2 b3 sv - bern b0 b1 b2 b3 su =
      (sv - su) * ((qb (3 * (b1 - b0)) (3 * (b2 - b1)) (3 * (b3 - b2)) sv sv +
        qb (3 * (b1 - b0)) (3 * (b2 - b1)) (3 * (b3 - b2)) su sv +
        qb (3 * (b1 - b0)) (3 * (b2 - b1)) (3 * (b3 - b2)) su su) / 3) := by
  simp only [bern, qb]
  field_simp
  ring

/-- On any interval `[a, b]` with `a ≠ b`, a piece is the cubic with the part's control values,
at the place of `t` along `[a, b]`. -/
lemma seg_eq_part (p q : Pt) (hpq : p.1 < q.1) {a b : F} (hab : a ≠ b) (t : F) :
    seg p q t = bern (part p q a b 0) (part p q a b 1) (part p q a b 2) (part p q a b 3)
      ((t - a) / (b - a)) := by
  have hd : (q.1 : F) - p.1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hpq.ne')
  have hba : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  have hσ : frac p q t = frac p q a + (t - a) / (b - a) * (frac p q b - frac p q a) := by
    simp only [frac]
    field_simp
    ring
  simp only [seg, hσ, part]
  exact bern_blossom _ _ _ _ _ _ _

/-- The slope of the control values of the part `[a, b]` of a piece (`j` = 0, 1, 2), per unit
of `t`; 0 when `a = b`. -/
def pe (p q : Pt) (a b : F) (j : ℕ) : F :=
  if a = b then 0 else 3 * (part p q a b (j + 1) - part p q a b j) / (b - a)

/-- The checker's `peQ` (over `ℚ`, in `Defs`) is `pe`. -/
theorem peQ_eq (p q : Pt) (a b : ℚ) (j : ℕ) :
    peQ p q a b j = pe p q a b j := by simp only [peQ, pe, partQ_eq]

/-- Lowest control slope of the part `[a, b]` of a piece. -/
def pLo (p q : Pt) (a b : F) : F := min (pe p q a b 0) (min (pe p q a b 1) (pe p q a b 2))

/-- The checker's `pLoQ` (over `ℚ`, in `Defs`) is `pLo`. -/
theorem pLoQ_eq (p q : Pt) (a b : ℚ) :
    pLoQ p q a b = pLo p q a b := by simp only [pLoQ, pLo, peQ_eq]

/-- Highest control slope of the part `[a, b]` of a piece. -/
def pHi (p q : Pt) (a b : F) : F := max (pe p q a b 0) (max (pe p q a b 1) (pe p q a b 2))

/-- The checker's `pHiQ` (over `ℚ`, in `Defs`) is `pHi`. -/
theorem pHiQ_eq (p q : Pt) (a b : ℚ) :
    pHiQ p q a b = pHi p q a b := by simp only [pHiQ, pHi, peQ_eq]

/-- **On a part `[a, b]` of a piece, the value rises by between `pLo` and `pHi` per unit.** -/
lemma part_sub (p q : Pt) (hpq : p.1 < q.1) {a b u v : F} (hau : a ≤ u) (huv : u ≤ v)
    (hvb : v ≤ b) :
    pLo p q a b * (v - u) ≤ seg p q v - seg p q u ∧
      seg p q v - seg p q u ≤ pHi p q a b * (v - u) := by
  rcases (hau.trans (huv.trans hvb)).eq_or_lt with hab | hab
  · -- `a = b`: then `u = v`.
    have hu : u = v := by rw [← hab] at hvb; linarith
    subst hu
    simp
  have hd : (0 : F) < b - a := sub_pos.2 hab
  have hne : a ≠ b := hab.ne
  set σu := (u - a) / (b - a)
  set σv := (v - a) / (b - a)
  have hσu0 : 0 ≤ σu := div_nonneg (by linarith) hd.le
  have hσu1 : σu ≤ 1 := (div_le_one hd).2 (by linarith)
  have hσv0 : 0 ≤ σv := div_nonneg (by linarith) hd.le
  have hσv1 : σv ≤ 1 := (div_le_one hd).2 (by linarith)
  set e0 := pe p q a b 0
  set e1 := pe p q a b 1
  set e2 := pe p q a b 2
  have key : seg p q v - seg p q u =
      (v - u) * ((qb e0 e1 e2 σv σv + qb e0 e1 e2 σu σv + qb e0 e1 e2 σu σu) / 3) := by
    rw [seg_eq_part p q hpq hne v, seg_eq_part p q hpq hne u, bern_sub]
    have hs : σv - σu = (v - u) / (b - a) := by
      simp only [σv, σu]; field_simp; ring
    rw [hs]
    simp only [e0, e1, e2, pe, hne, ite_false, qb, Nat.reduceAdd, σu, σv]
    field_simp
  have hA := qb_between e0 e1 e2 hσv0 hσv1 hσv0 hσv1
  have hB := qb_between e0 e1 e2 hσu0 hσu1 hσv0 hσv1
  have hC := qb_between e0 e1 e2 hσu0 hσu1 hσu0 hσu1
  have hw : 0 ≤ v - u := sub_nonneg.2 huv
  rw [key]
  constructor
  · have : pLo p q a b ≤
        (qb e0 e1 e2 σv σv + qb e0 e1 e2 σu σv + qb e0 e1 e2 σu σu) / 3 := by
      simp only [pLo]; linarith
    nlinarith
  · have : (qb e0 e1 e2 σv σv + qb e0 e1 e2 σu σv + qb e0 e1 e2 σu σu) / 3 ≤
        pHi p q a b := by
      simp only [pHi]; linarith
    nlinarith

/-- A lower bound of the slope of the table on `[a, b]`: the parts of the pieces that `[a, b]`
meets. -/
def sLo : List Pt → F → F → F
  | p :: q :: rest, a, b =>
    if b ≤ q.1 then pLo p q a b
    else if q.1 ≤ a then sLo (q :: rest) a b
    else min (pLo p q a q.1) (sLo (q :: rest) q.1 b)
  | _, _, _ => 0

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
/-- The checker's `sLoQ` (over `ℚ`, in `Defs`) is `sLo`. -/
theorem sLoQ_eq (a0 : List Pt) (a1 : ℚ) (a2 : ℚ) :
    sLoQ a0 a1 a2 = sLo a0 a1 a2 := by
  fun_induction sLoQ a0 a1 a2 <;>
    simp +zetaDelta only [sLoQ, sLo, pLoQ_eq, Rat.cast_id, *] <;>
    (try split_ifs) <;>
    first | rfl | (exfalso; linarith) | simp_all

/-- An upper bound of the slope of the table on `[a, b]`. -/
def sHi : List Pt → F → F → F
  | p :: q :: rest, a, b =>
    if b ≤ q.1 then pHi p q a b
    else if q.1 ≤ a then sHi (q :: rest) a b
    else max (pHi p q a q.1) (sHi (q :: rest) q.1 b)
  | _, _, _ => 0

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
/-- The checker's `sHiQ` (over `ℚ`, in `Defs`) is `sHi`. -/
theorem sHiQ_eq (a0 : List Pt) (a1 : ℚ) (a2 : ℚ) :
    sHiQ a0 a1 a2 = sHi a0 a1 a2 := by
  fun_induction sHiQ a0 a1 a2 <;>
    simp +zetaDelta only [sHiQ, sHi, pHiQ_eq, Rat.cast_id, *] <;>
    (try split_ifs) <;>
    first | rfl | (exfalso; linarith) | simp_all

/-- **On `[a, b]`, the value rises by between `sLo` and `sHi` per unit.** -/
theorem chord_on : ∀ (pts : List Pt), Sorted pts → ∀ {a b u v : F}, a ≤ u → u ≤ v → v ≤ b →
    sLo pts a b * (v - u) ≤ interp pts v - interp pts u ∧
      interp pts v - interp pts u ≤ sHi pts a b * (v - u)
  | [], _, _, _, _, _, _, _, _ => by simp [sLo, sHi, interp]
  | [p], _, _, _, _, _, _, _, _ => by simp [sLo, sHi, interp]
  | p :: q :: rest, hs, a, b, u, v, hau, huv, hvb => by
    have hpq : p.1 < q.1 := (List.isChain_cons_cons.1 hs).1
    have hs' : Sorted (q :: rest) := (List.isChain_cons_cons.1 hs).2
    have hne : p.1 ≠ q.1 := hpq.ne
    have hq := interp_head (F := F) q rest hs'
    have tail_eq : ∀ s : F, (q.1 : F) ≤ s → interp (p :: q :: rest) s = interp (q :: rest) s := by
      intro s hs
      simp only [interp]
      split_ifs with h
      · have : s = q.1 := le_antisymm h hs
        rw [this, seg_right _ _ hne, hq]
      · rfl
    have head_eq : ∀ s : F, s ≤ q.1 → interp (p :: q :: rest) s = seg p q s := by
      intro s hs; simp only [interp, hs, ↓reduceIte]
    simp only [sLo, sHi]
    split_ifs with h1 h2
    · rw [head_eq v (hvb.trans h1), head_eq u ((huv.trans hvb).trans h1)]
      exact part_sub p q hpq hau huv hvb
    · rw [tail_eq v (h2.trans (hau.trans huv)), tail_eq u (h2.trans hau)]
      exact chord_on (q :: rest) hs' hau huv hvb
    · rw [not_le] at h1 h2
      by_cases hv : v ≤ q.1
      · rw [head_eq v hv, head_eq u (huv.trans hv)]
        have := part_sub p q hpq hau huv hv
        have hw : 0 ≤ v - u := sub_nonneg.2 huv
        constructor
        · nlinarith [min_le_left (pLo p q a (q.1 : F)) (sLo (q :: rest) (q.1 : F) b)]
        · nlinarith [le_max_left (pHi p q a (q.1 : F)) (sHi (q :: rest) (q.1 : F) b)]
      · rw [not_le] at hv
        by_cases hu : (q.1 : F) ≤ u
        · rw [tail_eq v (hu.trans huv), tail_eq u hu]
          have := chord_on (q :: rest) hs' hu huv hvb
          have hw : 0 ≤ v - u := sub_nonneg.2 huv
          constructor
          · nlinarith [min_le_right (pLo p q a (q.1 : F)) (sLo (q :: rest) (q.1 : F) b)]
          · nlinarith [le_max_right (pHi p q a (q.1 : F)) (sHi (q :: rest) (q.1 : F) b)]
        · rw [not_le] at hu
          have A := part_sub p q hpq hau hu.le (le_refl (q.1 : F))
          have B := chord_on (q :: rest) hs' (le_refl (q.1 : F)) hv.le hvb
          rw [← head_eq (q.1 : F) le_rfl, ← head_eq u hu.le] at A
          rw [← tail_eq v hv.le, ← tail_eq (q.1 : F) le_rfl] at B
          have w1 : 0 ≤ (q.1 : F) - u := by linarith
          have w2 : 0 ≤ v - q.1 := by linarith
          set m := min (pLo p q a (q.1 : F)) (sLo (q :: rest) (q.1 : F) b)
          set M := max (pHi p q a (q.1 : F)) (sHi (q :: rest) (q.1 : F) b)
          have m1 : m * ((q.1 : F) - u) ≤ pLo p q a (q.1 : F) * ((q.1 : F) - u) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) w1
          have m2 : m * (v - q.1) ≤ sLo (q :: rest) (q.1 : F) b * (v - q.1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) w2
          have M1 : pHi p q a (q.1 : F) * ((q.1 : F) - u) ≤ M * ((q.1 : F) - u) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) w1
          have M2 : sHi (q :: rest) (q.1 : F) b * (v - q.1) ≤ M * (v - q.1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) w2
          constructor
          · nlinarith [A.1, B.1]
          · nlinarith [A.2, B.2]

/-- Every piece's slope bounds lie between `m` and `M`. -/
def SlopesIn (m M : ℚ) (pts : List Pt) : Prop :=
  pts.IsChain fun p q => m ≤ dLo p q ∧ dHi p q ≤ M

instance (m M : ℚ) (pts : List Pt) : Decidable (SlopesIn m M pts) := by
  unfold SlopesIn; infer_instance

/-- The checker's `SlopesInQ` (over `ℚ`, in `Defs`, written by hand) is `SlopesIn`. -/
theorem SlopesInQ_eq (m M : ℚ) (pts : List Pt) : SlopesInQ m M pts = SlopesIn m M pts := by
  simp only [SlopesInQ, SlopesIn]
  exact propext (isChainB_iff _ pts)

/-- **Inside the table, the value rises by between `m` and `M` per unit**, when every piece's
slope bounds lie between `m` and `M`. -/
theorem chord_bounds {m M : ℚ} : ∀ (pts : List Pt), Sorted pts → SlopesIn m M pts →
    ∀ {u v : F}, (∀ p ∈ pts.head?, (p.1 : F) ≤ u) → (∀ q ∈ pts.getLast?, v ≤ q.1) →
      pts ≠ [] → u ≤ v →
      (m : F) * (v - u) ≤ interp pts v - interp pts u ∧
        interp pts v - interp pts u ≤ (M : F) * (v - u)
  | [], _, _, _, _, _, _, h, _ => absurd rfl h
  | [p], _, _, u, v, hu, hv, _, huv => by
    have h1 : (p.1 : F) ≤ u := hu p rfl
    have h2 : v ≤ p.1 := hv p rfl
    have : v - u = 0 := by linarith
    simp [interp, this]
  | p :: q :: rest, hs, hm, u, v, hu, hv, _, huv => by
    have hpq : p.1 < q.1 := (List.isChain_cons_cons.1 hs).1
    have hs' : Sorted (q :: rest) := (List.isChain_cons_cons.1 hs).2
    have hm0 := (List.isChain_cons_cons.1 hm).1
    have hm' : SlopesIn m M (q :: rest) := (List.isChain_cons_cons.1 hm).2
    have hne : p.1 ≠ q.1 := hpq.ne
    have hq := interp_head (F := F) q rest hs'
    have hp1 : (p.1 : F) ≤ u := hu p rfl
    have hv' : ∀ r ∈ (q :: rest).getLast?, v ≤ r.1 := by
      intro r hr
      exact hv r (by rw [List.getLast?_cons_cons]; exact hr)
    have tail_eq : ∀ s : F, (q.1 : F) ≤ s → interp (p :: q :: rest) s = interp (q :: rest) s := by
      intro s hs
      simp only [interp]
      split_ifs with h
      · have : s = q.1 := le_antisymm h hs
        rw [this, seg_right _ _ hne, hq]
      · rfl
    have seg_case : ∀ {a b : F}, (p.1 : F) ≤ a → a ≤ b → b ≤ q.1 →
        (m : F) * (b - a) ≤ interp (p :: q :: rest) b - interp (p :: q :: rest) a ∧
          interp (p :: q :: rest) b - interp (p :: q :: rest) a ≤ (M : F) * (b - a) := by
      intro a b hpa hab hb
      have ha : a ≤ q.1 := hab.trans hb
      simp only [interp, ha, hb, ↓reduceIte]
      have := seg_sub p q hpq hpa hab hb
      have e1 : (m : F) ≤ dLo p q := by exact_mod_cast hm0.1
      have e2 : (dHi p q : F) ≤ M := by exact_mod_cast hm0.2
      have hd : (0 : F) ≤ b - a := sub_nonneg.2 hab
      exact ⟨(mul_le_mul_of_nonneg_right e1 hd).trans this.1,
        this.2.trans (mul_le_mul_of_nonneg_right e2 hd)⟩
    by_cases h1 : v ≤ q.1
    · exact seg_case hp1 huv h1
    · rw [not_le] at h1
      by_cases h2 : (q.1 : F) ≤ u
      · rw [tail_eq v (h2.trans huv), tail_eq u h2]
        exact chord_bounds (q :: rest) hs' hm' (fun r hr => by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hr
          rw [← hr]; exact h2) hv' (List.cons_ne_nil _ _) huv
      · rw [not_le] at h2
        have A := seg_case hp1 h2.le le_rfl
        have B := chord_bounds (q :: rest) hs' hm' (u := (q.1 : F)) (v := v) (fun r hr => by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hr
          rw [← hr]) hv' (List.cons_ne_nil _ _) h1.le
        rw [← tail_eq v h1.le, ← tail_eq (q.1 : F) le_rfl] at B
        constructor
        · nlinarith [A.1, B.1]
        · nlinarith [A.2, B.2]

/-- **The curve is continuous** (for a sorted table, in `ℝ`). -/
theorem continuous_interp : ∀ (pts : List Pt), Sorted pts →
    Continuous fun t : ℝ => interp pts t
  | [], _ => continuous_const
  | [p], _ => continuous_const
  | p :: q :: rest, hs => by
    have hpq : p.1 < q.1 := (List.isChain_cons_cons.1 hs).1
    have hs' : Sorted (q :: rest) := (List.isChain_cons_cons.1 hs).2
    have hne : p.1 ≠ q.1 := hpq.ne
    simp only [interp]
    refine Continuous.if_le ?_ (continuous_interp (q :: rest) hs') continuous_id
      continuous_const ?_
    · change Continuous fun t : ℝ => seg p q t
      unfold seg bern frac
      fun_prop
    · intro t ht
      rw [ht, seg_right _ _ hne, interp_head q rest hs']

/-- Computing with fractions gives the same piece value as in `ℝ`. -/
lemma cast_part (p q : Pt) (a b : ℚ) (i : ℕ) :
    ((part p q a b i : ℚ) : ℝ) = part p q (a : ℝ) (b : ℝ) i := by
  rcases i with _ | _ | _ | i <;> simp [part, blossom, frac]

/-- Computing with fractions gives the same lowest value as in `ℝ`. -/
theorem cast_rangeLo : ∀ (pts : List Pt) (a b : ℚ),
    ((rangeLo pts a b : ℚ) : ℝ) = rangeLo pts (a : ℝ) (b : ℝ)
  | [], _, _ => by simp [rangeLo]
  | [p], _, _ => by simp [rangeLo]
  | p :: q :: rest, a, b => by
    simp only [rangeLo, Rat.cast_le, Rat.cast_id]
    split_ifs
    · simp only [segLo, Rat.cast_min, cast_part]
    · exact cast_rangeLo (q :: rest) a b
    · rw [Rat.cast_min, cast_rangeLo (q :: rest) q.1 b]
      simp only [segLo, Rat.cast_min, cast_part]

/-- Computing with fractions gives the same highest value as in `ℝ`. -/
theorem cast_rangeHi : ∀ (pts : List Pt) (a b : ℚ),
    ((rangeHi pts a b : ℚ) : ℝ) = rangeHi pts (a : ℝ) (b : ℝ)
  | [], _, _ => by simp [rangeHi]
  | [p], _, _ => by simp [rangeHi]
  | p :: q :: rest, a, b => by
    simp only [rangeHi, Rat.cast_le, Rat.cast_id]
    split_ifs
    · simp only [segHi, Rat.cast_max, cast_part]
    · exact cast_rangeHi (q :: rest) a b
    · rw [Rat.cast_max, cast_rangeHi (q :: rest) q.1 b]
      simp only [segHi, Rat.cast_max, cast_part]

/-- Computing with fractions gives the same part slope as in `ℝ`. -/
lemma cast_pe (p q : Pt) (a b : ℚ) (j : ℕ) :
    ((pe p q a b j : ℚ) : ℝ) = pe p q (a : ℝ) (b : ℝ) j := by
  simp only [pe, Rat.cast_inj]
  split_ifs
  · simp
  · push_cast
    rw [cast_part, cast_part]

/-- Computing with fractions gives the same lowest slope as in `ℝ`. -/
theorem cast_sLo : ∀ (pts : List Pt) (a b : ℚ),
    ((sLo pts a b : ℚ) : ℝ) = sLo pts (a : ℝ) (b : ℝ)
  | [], _, _ => by simp [sLo]
  | [p], _, _ => by simp [sLo]
  | p :: q :: rest, a, b => by
    simp only [sLo, Rat.cast_le, Rat.cast_id]
    split_ifs
    · simp only [pLo, Rat.cast_min, cast_pe]
    · exact cast_sLo (q :: rest) a b
    · rw [Rat.cast_min, cast_sLo (q :: rest) q.1 b]
      simp only [pLo, Rat.cast_min, cast_pe]

/-- Computing with fractions gives the same highest slope as in `ℝ`. -/
theorem cast_sHi : ∀ (pts : List Pt) (a b : ℚ),
    ((sHi pts a b : ℚ) : ℝ) = sHi pts (a : ℝ) (b : ℝ)
  | [], _, _ => by simp [sHi]
  | [p], _, _ => by simp [sHi]
  | p :: q :: rest, a, b => by
    simp only [sHi, Rat.cast_le, Rat.cast_id]
    split_ifs
    · simp only [pHi, Rat.cast_max, cast_pe]
    · exact cast_sHi (q :: rest) a b
    · rw [Rat.cast_max, cast_sHi (q :: rest) q.1 b]
      simp only [pHi, Rat.cast_max, cast_pe]

end Curve

end Englib
