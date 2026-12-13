/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Table.Curve

/-!
# Tables of two inputs read on smooth curves

A two-input curve table has rows at increasing values `y` of the second input. Each row holds two
curve tables along the first input `x` (`Englib.Core.Table.Curve`): the values, and the slopes along
`y`. At a given `x`, the rows give values and `y`-slopes at each row's `y`, and between two rows
the value is read on the cubic with these values and slopes at both ends (cubic Hermite
interpolation, as along `x`). The table is smooth in both inputs inside each piece and has no
jumps anywhere. A pump chart (head against flow, one curve per speed) or a heat pump chart (power
against outdoor temperature, one curve per water temperature) is such a table.

The value between two rows is a cubic in Bernstein form whose four control values depend on `x`.
Their ranges on `[xa, xb]` come from the rows' curve tables. The control values of the part of a
piece between `ya` and `yb` are fixed combinations of these four (the blossom), so their ranges
follow by interval sums, and the value lies between the smallest and the largest. Slopes along
`x` use the same sums with the slope ranges of the rows' curves; slopes along `y` use the
differences of neighbouring part control values.

## Main definitions

* `Curve2.interp rows x y`: the value at `(x, y)`.
* `Curve2.vLo`, `Curve2.vHi`: bounds of the value on a box.
* `Curve2.xsLo`, `Curve2.xsHi`, `Curve2.ysLo`, `Curve2.ysHi`: bounds of the slopes along `x` and
  along `y` on a box.

## Main statements

* `Curve2.mem_range`: **on the box, the value lies between `vLo` and `vHi`**.
* `Curve2.x_chord`: **along `x`, the value rises by between `xsLo` and `xsHi` per unit**.
* `Curve2.y_chord`: **along `y`, the value rises by between `ysLo` and `ysHi` per unit**.
* `Curve2.continuous_interp`: **the table has no jumps**.

## Tags

table, two inputs, bicubic Hermite interpolation, chart, Bernstein polynomial, blossom

## Summary

- Contents: tables of two inputs read on smooth curves (pump and heat pump charts)
- Results: **on any box, the value and its slopes along both inputs stay within bounds from the
  rows' curves; the table has no jumps**
-/

@[expose] public section

namespace Englib

namespace Curve2

open Curve

/-- A row of a two-input curve table: the value `y` of the second input; the curve of values
along the first input `x` (points `(x, value, slope along x)`); and the curve of slopes along `y`
(points `(x, slope along y, its slope along x)`). -/
abbrev Row := ℚ × List Pt × List Pt

/-- A two-input curve table: its rows. -/
abbrev Rows := List Row

/-- The rows have increasing `y`, and the points of both curves of each row have increasing
`x`. -/
def Sorted (rows : Rows) : Prop :=
  rows.IsChain (fun r q => r.1 < q.1) ∧ ∀ r ∈ rows, Curve.Sorted r.2.1 ∧ Curve.Sorted r.2.2

instance (rows : Rows) : Decidable (Sorted rows) := by unfold Sorted; infer_instance

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- The value of row `r` at `x`. -/
def val (r : Row) (x : F) : F := Curve.interp r.2.1 x

/-- The slope along `y` of row `r` at `x`. -/
def dy (r : Row) (x : F) : F := Curve.interp r.2.2 x

/-- Control value `j` (0 to 3) along `y` of the piece between rows `r` and `q`, at `x`: the
value at `r`; the value at `r` moved along its `y`-slope by a third of the piece; the same from
`q`; the value at `q`. -/
def ctl (r q : Row) (x : F) (j : ℕ) : F :=
  match j with
  | 0 => val r x
  | 1 => val r x + (q.1 - r.1) * dy r x / 3
  | 2 => val q x - (q.1 - r.1) * dy q x / 3
  | _ => val q x

/-- Where `y` is between the rows `r` (0) and `q` (1). -/
def yfrac (r q : Row) (y : F) : F := (y - r.1) / (q.1 - r.1)

/-- The piece of the table between rows `r` and `q`, at `(x, y)`. -/
def seg2 (r q : Row) (x y : F) : F :=
  bern (ctl r q x 0) (ctl r q x 1) (ctl r q x 2) (ctl r q x 3) (yfrac r q y)

/-- The value of the table at `(x, y)` (below the first row the first piece goes on, above the
last row the last row is kept). -/
def interp : Rows → F → F → F
  | [], _, _ => 0
  | [r], x, _ => val r x
  | r :: q :: rest, x, y => if y ≤ q.1 then seg2 r q x y else interp (q :: rest) x y

/-! ### Ranges of combinations of control values -/

/-- The lowest value of `c σ` for `σ` from `lo` to `hi`. -/
def tLo (c lo hi : ℚ) : ℚ := min (c * lo) (c * hi)

/-- The highest value of `c σ` for `σ` from `lo` to `hi`. -/
def tHi (c lo hi : ℚ) : ℚ := max (c * lo) (c * hi)

lemma t_mem (c lo hi : ℚ) {σ : ℝ} (h1 : (lo : ℝ) ≤ σ) (h2 : σ ≤ hi) :
    ((tLo c lo hi : ℚ) : ℝ) ≤ c * σ ∧ (c : ℝ) * σ ≤ ((tHi c lo hi : ℚ) : ℝ) := by
  simp only [tLo, tHi]
  push_cast
  rcases le_total 0 (c : ℝ) with hc | hc
  · exact ⟨min_le_of_left_le (by nlinarith), le_max_of_le_right (by nlinarith)⟩
  · exact ⟨min_le_of_right_le (by nlinarith), le_max_of_le_left (by nlinarith)⟩

/-- The weight of control value `j` in the blossom at `(a, b, c)`. -/
def wt (a b c : ℚ) (j : ℕ) : ℚ :=
  match j with
  | 0 => (1 - a) * (1 - b) * (1 - c)
  | 1 => a * (1 - b) * (1 - c) + (1 - a) * b * (1 - c) + (1 - a) * (1 - b) * c
  | 2 => a * b * (1 - c) + a * (1 - b) * c + (1 - a) * b * c
  | _ => a * b * c

/-- The weight of control value `j` in control value `i` of the part from `sa` to `sb`. -/
def pw (sa sb : ℚ) (i j : ℕ) : ℚ :=
  match i with
  | 0 => wt sa sa sa j
  | 1 => wt sa sa sb j
  | 2 => wt sa sb sb j
  | _ => wt sb sb sb j

/-- First blossom argument of part control value `i` of the part from `sa` to `sb`: the
arguments are `(sa, sa, sa)`, `(sa, sa, sb)`, `(sa, sb, sb)` and `(sb, sb, sb)`. -/
def arg1 (sa sb : ℚ) (i : ℕ) : ℚ := if i < 3 then sa else sb

/-- Second blossom argument of part control value `i`. -/
def arg2 (sa sb : ℚ) (i : ℕ) : ℚ := if i < 2 then sa else sb

/-- Third blossom argument of part control value `i`. -/
def arg3 (sa sb : ℚ) (i : ℕ) : ℚ := if i < 1 then sa else sb

/-- Control value `i` of the part from `sa` to `sb` of a cubic with control values `c`. -/
noncomputable def partC (c : ℕ → ℝ) (sa sb : ℚ) (i : ℕ) : ℝ :=
  blossom (c 0) (c 1) (c 2) (c 3) (arg1 sa sb i) (arg2 sa sb i) (arg3 sa sb i)

lemma partC_eq (c : ℕ → ℝ) (sa sb : ℚ) (i : ℕ) :
    partC c sa sb i = (pw sa sb i 0 : ℝ) * c 0 + (pw sa sb i 1 : ℝ) * c 1 +
      (pw sa sb i 2 : ℝ) * c 2 + (pw sa sb i 3 : ℝ) * c 3 := by
  rcases i with _ | _ | _ | i
  · simp [partC, pw, wt, blossom, arg1, arg2, arg3]; ring
  · simp [partC, pw, wt, blossom, arg1, arg2, arg3]; ring
  · simp [partC, pw, wt, blossom, arg1, arg2, arg3]; ring
  · have h3 : ¬ (i + 1 + 1 + 1 < 3) := by omega
    have h2 : ¬ (i + 1 + 1 + 1 < 2) := by omega
    have h1 : ¬ (i + 1 + 1 + 1 < 1) := by omega
    simp only [partC, pw, wt, blossom, arg1, arg2, arg3, h1, h2, h3, ite_false]
    push_cast
    ring

/-- A lower bound of `∑ⱼ wⱼ cⱼ` when each `cⱼ` is between `L j` and `H j`. -/
def comboLo (w L H : ℕ → ℚ) : ℚ :=
  tLo (w 0) (L 0) (H 0) + tLo (w 1) (L 1) (H 1) + tLo (w 2) (L 2) (H 2) + tLo (w 3) (L 3) (H 3)

/-- An upper bound of `∑ⱼ wⱼ cⱼ` when each `cⱼ` is between `L j` and `H j`. -/
def comboHi (w L H : ℕ → ℚ) : ℚ :=
  tHi (w 0) (L 0) (H 0) + tHi (w 1) (L 1) (H 1) + tHi (w 2) (L 2) (H 2) + tHi (w 3) (L 3) (H 3)

/-- The control values `c` lie in their ranges. -/
def InK (L H : ℕ → ℚ) (c : ℕ → ℝ) : Prop := ∀ j, j < 4 → (L j : ℝ) ≤ c j ∧ c j ≤ H j

lemma combo_mem {L H w : ℕ → ℚ} {c : ℕ → ℝ} (hc : InK L H c) :
    ((comboLo w L H : ℚ) : ℝ) ≤ (w 0 : ℝ) * c 0 + (w 1 : ℝ) * c 1 + (w 2 : ℝ) * c 2 +
      (w 3 : ℝ) * c 3 ∧
    (w 0 : ℝ) * c 0 + (w 1 : ℝ) * c 1 + (w 2 : ℝ) * c 2 + (w 3 : ℝ) * c 3 ≤
      ((comboHi w L H : ℚ) : ℝ) := by
  have h0 := t_mem (w 0) (L 0) (H 0) (hc 0 (by norm_num)).1 (hc 0 (by norm_num)).2
  have h1 := t_mem (w 1) (L 1) (H 1) (hc 1 (by norm_num)).1 (hc 1 (by norm_num)).2
  have h2 := t_mem (w 2) (L 2) (H 2) (hc 2 (by norm_num)).1 (hc 2 (by norm_num)).2
  have h3 := t_mem (w 3) (L 3) (H 3) (hc 3 (by norm_num)).1 (hc 3 (by norm_num)).2
  simp only [comboLo, comboHi]
  push_cast
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- Lowest of the ranges of the four part control values. -/
def hullLo (L H : ℕ → ℚ) (sa sb : ℚ) : ℚ :=
  min (min (comboLo (pw sa sb 0) L H) (comboLo (pw sa sb 1) L H))
    (min (comboLo (pw sa sb 2) L H) (comboLo (pw sa sb 3) L H))

/-- Highest of the ranges of the four part control values. -/
def hullHi (L H : ℕ → ℚ) (sa sb : ℚ) : ℚ :=
  max (max (comboHi (pw sa sb 0) L H) (comboHi (pw sa sb 1) L H))
    (max (comboHi (pw sa sb 2) L H) (comboHi (pw sa sb 3) L H))

lemma partC_mem {L H : ℕ → ℚ} {c : ℕ → ℝ} (hc : InK L H c) (sa sb : ℚ) (i : ℕ) :
    ((comboLo (pw sa sb i) L H : ℚ) : ℝ) ≤ partC c sa sb i ∧
      partC c sa sb i ≤ ((comboHi (pw sa sb i) L H : ℚ) : ℝ) := by
  rw [partC_eq]
  exact combo_mem hc

/-- The cubic at `s` is the cubic of the part from `sa` to `sb`, at the place of `s` along it. -/
lemma bern_part (c : ℕ → ℝ) {sa sb : ℚ} (hab : sa ≠ sb) (s : ℝ) :
    bern (c 0) (c 1) (c 2) (c 3) s =
      bern (partC c sa sb 0) (partC c sa sb 1) (partC c sa sb 2) (partC c sa sb 3)
        ((s - sa) / (sb - sa)) := by
  have hne : ((sb : ℝ) - sa) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab.symm)
  have e : s = (sa : ℝ) + (s - sa) / (sb - sa) * ((sb : ℝ) - sa) := by field_simp; ring
  conv_lhs => rw [e]
  simp only [partC, arg1, arg2, arg3]
  norm_num
  exact bern_blossom _ _ _ _ _ _ _

/-- **A cubic whose control values lie in their ranges stays between `hullLo` and `hullHi`** for
`s` from `sa` to `sb`. -/
theorem hull_mem {L H : ℕ → ℚ} {c : ℕ → ℝ} (hc : InK L H c) {sa sb : ℚ} (hab : sa ≤ sb) {s : ℝ}
    (h1 : (sa : ℝ) ≤ s) (h2 : s ≤ sb) :
    ((hullLo L H sa sb : ℚ) : ℝ) ≤ bern (c 0) (c 1) (c 2) (c 3) s ∧
      bern (c 0) (c 1) (c 2) (c 3) s ≤ ((hullHi L H sa sb : ℚ) : ℝ) := by
  have P := fun i => partC_mem hc sa sb i
  have lo : ∀ i, ((hullLo L H sa sb : ℚ) : ℝ) ≤ ((comboLo (pw sa sb i) L H : ℚ) : ℝ) ∨ 3 < i := by
    intro i
    rcases i with _ | _ | _ | _ | i
    · left; simp only [hullLo]; push_cast
      exact (min_le_left _ _).trans (min_le_left _ _)
    · left; simp only [hullLo]; push_cast
      exact (min_le_left _ _).trans (min_le_right _ _)
    · left; simp only [hullLo]; push_cast
      exact (min_le_right _ _).trans (min_le_left _ _)
    · left; simp only [hullLo]; push_cast
      exact (min_le_right _ _).trans (min_le_right _ _)
    · right; omega
  have hi : ∀ i, ((comboHi (pw sa sb i) L H : ℚ) : ℝ) ≤ ((hullHi L H sa sb : ℚ) : ℝ) ∨ 3 < i := by
    intro i
    rcases i with _ | _ | _ | _ | i
    · left; simp only [hullHi]; push_cast
      exact (le_max_left _ _).trans (le_max_left _ _)
    · left; simp only [hullHi]; push_cast
      exact (le_max_right _ _).trans (le_max_left _ _)
    · left; simp only [hullHi]; push_cast
      exact (le_max_left _ _).trans (le_max_right _ _)
    · left; simp only [hullHi]; push_cast
      exact (le_max_right _ _).trans (le_max_right _ _)
    · right; omega
  have l0 := (lo 0).resolve_right (by omega)
  have l1 := (lo 1).resolve_right (by omega)
  have l2 := (lo 2).resolve_right (by omega)
  have l3 := (lo 3).resolve_right (by omega)
  have u0 := (hi 0).resolve_right (by omega)
  have u1 := (hi 1).resolve_right (by omega)
  have u2 := (hi 2).resolve_right (by omega)
  have u3 := (hi 3).resolve_right (by omega)
  rcases hab.eq_or_lt with he | hlt
  · -- One point: the value is part control value 0.
    subst he
    have hs : s = sa := le_antisymm h2 h1
    subst hs
    have e : bern (c 0) (c 1) (c 2) (c 3) (sa : ℝ) = partC c sa sa 0 := by
      simp only [partC, arg1, arg2, arg3]
      norm_num
      simp only [bern, blossom]
      ring
    rw [e]
    exact ⟨l0.trans (P 0).1, (P 0).2.trans u0⟩
  · have hd : (0 : ℝ) < (sb : ℝ) - sa := sub_pos.2 (by exact_mod_cast hlt)
    rw [bern_part c hlt.ne s]
    have hσ0 : 0 ≤ (s - sa) / ((sb : ℝ) - sa) := div_nonneg (by linarith) hd.le
    have hσ1 : (s - sa) / ((sb : ℝ) - sa) ≤ 1 := (div_le_one hd).2 (by linarith)
    have hb := bern_between (partC c sa sb 0) (partC c sa sb 1) (partC c sa sb 2)
      (partC c sa sb 3) hσ0 hσ1
    constructor
    · refine le_trans ?_ hb.1
      simp only [le_min_iff]
      exact ⟨⟨l0.trans (P 0).1, l1.trans (P 1).1⟩, l2.trans (P 2).1, l3.trans (P 3).1⟩
    · refine hb.2.trans ?_
      simp only [max_le_iff]
      exact ⟨⟨(P 0).2.trans u0, (P 1).2.trans u1⟩, (P 2).2.trans u2, (P 3).2.trans u3⟩

/-! ### Slopes along `y` on one piece -/

/-- A lower bound of the change between part control values `i` and `i + 1`. -/
def stepLo (L H : ℕ → ℚ) (sa sb : ℚ) (i : ℕ) : ℚ :=
  comboLo (fun j => pw sa sb (i + 1) j - pw sa sb i j) L H

/-- An upper bound of the change between part control values `i` and `i + 1`. -/
def stepHi (L H : ℕ → ℚ) (sa sb : ℚ) (i : ℕ) : ℚ :=
  comboHi (fun j => pw sa sb (i + 1) j - pw sa sb i j) L H

lemma step_mem {L H : ℕ → ℚ} {c : ℕ → ℝ} (hc : InK L H c) (sa sb : ℚ) (i : ℕ) :
    ((stepLo L H sa sb i : ℚ) : ℝ) ≤ partC c sa sb (i + 1) - partC c sa sb i ∧
      partC c sa sb (i + 1) - partC c sa sb i ≤ ((stepHi L H sa sb i : ℚ) : ℝ) := by
  have e : partC c sa sb (i + 1) - partC c sa sb i =
      (((pw sa sb (i + 1) 0 - pw sa sb i 0 : ℚ)) : ℝ) * c 0 +
        (((pw sa sb (i + 1) 1 - pw sa sb i 1 : ℚ)) : ℝ) * c 1 +
        (((pw sa sb (i + 1) 2 - pw sa sb i 2 : ℚ)) : ℝ) * c 2 +
        (((pw sa sb (i + 1) 3 - pw sa sb i 3 : ℚ)) : ℝ) * c 3 := by
    rw [partC_eq, partC_eq]; push_cast; ring
  rw [e]
  exact combo_mem (w := fun j => pw sa sb (i + 1) j - pw sa sb i j) hc

/-- **Along `y` on the part from `sa` to `sb` of a piece of height `h`**: the lowest slope per
unit of `y`, from the changes between part control values; `ya`, `yb` are the ends of the part
in `y` (0 when they are equal). -/
def pyLo (L H : ℕ → ℚ) (sa sb ya yb : ℚ) : ℚ :=
  if ya = yb then 0 else
    3 * min (stepLo L H sa sb 0) (min (stepLo L H sa sb 1) (stepLo L H sa sb 2)) / (yb - ya)

/-- The highest slope per unit of `y` on the part (see `pyLo`). -/
def pyHi (L H : ℕ → ℚ) (sa sb ya yb : ℚ) : ℚ :=
  if ya = yb then 0 else
    3 * max (stepHi L H sa sb 0) (max (stepHi L H sa sb 1) (stepHi L H sa sb 2)) / (yb - ya)

/-- **On a part of a cubic in `y`, the value rises by between `pyLo` and `pyHi` per unit of
`y`.** Here `s` runs along the cubic as `(y − y₀) / h`, and the part goes from `ya` to `yb`. -/
theorem part_y {L H : ℕ → ℚ} {c : ℕ → ℝ} (hc : InK L H c) {y0 h : ℚ} (hh : 0 < h)
    {ya yb : ℚ} {u v : ℝ} (hau : (ya : ℝ) ≤ u) (huv : u ≤ v) (hvb : v ≤ yb) :
    let sa : ℚ := (ya - y0) / h
    let sb : ℚ := (yb - y0) / h
    ((pyLo L H sa sb ya yb : ℚ) : ℝ) * (v - u) ≤
        bern (c 0) (c 1) (c 2) (c 3) ((v - y0) / h) - bern (c 0) (c 1) (c 2) (c 3) ((u - y0) / h) ∧
      bern (c 0) (c 1) (c 2) (c 3) ((v - y0) / h) - bern (c 0) (c 1) (c 2) (c 3) ((u - y0) / h) ≤
        ((pyHi L H sa sb ya yb : ℚ) : ℝ) * (v - u) := by
  intro sa sb
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  rcases (hau.trans (huv.trans hvb)).eq_or_lt with hab | hab
  · -- `ya = yb`: then `u = v`.
    have hu : u = v := by
      have : (ya : ℝ) = yb := hab
      linarith [le_antisymm (hvb.trans this.symm.le) (hau.trans huv)]
    subst hu
    simp
  have hab' : ya < yb := by exact_mod_cast hab
  have hsab : sa ≠ sb := by
    intro he
    simp only [sa, sb] at he
    have : ya - y0 = yb - y0 := by
      field_simp at he; linarith
    linarith
  have hw : ((yb : ℝ) - ya) ≠ 0 := sub_ne_zero.2 (ne_of_gt hab)
  have hsd : ((sb : ℝ) - sa) = ((yb : ℝ) - ya) / h := by
    simp only [sa, sb]; push_cast; field_simp; ring
  -- Where `u` and `v` are along the part.
  have hσ : ∀ t : ℝ, ((t - y0) / h - sa) / ((sb : ℝ) - sa) = (t - ya) / ((yb : ℝ) - ya) := by
    intro t
    rw [hsd]
    simp only [sa]
    push_cast
    field_simp
    ring
  set σu := (u - ya) / ((yb : ℝ) - ya)
  set σv := (v - ya) / ((yb : ℝ) - ya)
  have hd : (0 : ℝ) < (yb : ℝ) - ya := sub_pos.2 hab
  have hσu0 : 0 ≤ σu := div_nonneg (by linarith) hd.le
  have hσu1 : σu ≤ 1 := (div_le_one hd).2 (by linarith)
  have hσv0 : 0 ≤ σv := div_nonneg (by linarith) hd.le
  have hσv1 : σv ≤ 1 := (div_le_one hd).2 (by linarith)
  set p : ℕ → ℝ := partC c sa sb
  set e0 := 3 * (p 1 - p 0)
  set e1 := 3 * (p 2 - p 1)
  set e2 := 3 * (p 3 - p 2)
  have key : bern (c 0) (c 1) (c 2) (c 3) ((v - y0) / h) -
      bern (c 0) (c 1) (c 2) (c 3) ((u - y0) / h) =
      (v - u) / ((yb : ℝ) - ya) *
        ((qb e0 e1 e2 σv σv + qb e0 e1 e2 σu σv + qb e0 e1 e2 σu σu) / 3) := by
    rw [bern_part c hsab, bern_part c hsab, hσ, hσ, bern_sub]
    simp only [σu, σv, e0, e1, e2, p]
    field_simp
    ring
  have S0 := step_mem hc sa sb 0
  have S1 := step_mem hc sa sb 1
  have S2 := step_mem hc sa sb 2
  have hA := qb_between e0 e1 e2 hσv0 hσv1 hσv0 hσv1
  have hB := qb_between e0 e1 e2 hσu0 hσu1 hσv0 hσv1
  have hC := qb_between e0 e1 e2 hσu0 hσu1 hσu0 hσu1
  have hne : ya ≠ yb := hab'.ne
  have hlo : ((pyLo L H sa sb ya yb : ℚ) : ℝ) =
      3 * min ((stepLo L H sa sb 0 : ℚ) : ℝ) (min ((stepLo L H sa sb 1 : ℚ) : ℝ)
        ((stepLo L H sa sb 2 : ℚ) : ℝ)) / ((yb : ℝ) - ya) := by
    simp only [pyLo, hne, ite_false]; push_cast; ring
  have hhi : ((pyHi L H sa sb ya yb : ℚ) : ℝ) =
      3 * max ((stepHi L H sa sb 0 : ℚ) : ℝ) (max ((stepHi L H sa sb 1 : ℚ) : ℝ)
        ((stepHi L H sa sb 2 : ℚ) : ℝ)) / ((yb : ℝ) - ya) := by
    simp only [pyHi, hne, ite_false]; push_cast; ring
  -- The three control slopes lie between `3 · min stepLo` and `3 · max stepHi`.
  set m := min ((stepLo L H sa sb 0 : ℚ) : ℝ) (min ((stepLo L H sa sb 1 : ℚ) : ℝ)
    ((stepLo L H sa sb 2 : ℚ) : ℝ))
  set M := max ((stepHi L H sa sb 0 : ℚ) : ℝ) (max ((stepHi L H sa sb 1 : ℚ) : ℝ)
    ((stepHi L H sa sb 2 : ℚ) : ℝ))
  have m0 : 3 * m ≤ e0 := by
    have : m ≤ ((stepLo L H sa sb 0 : ℚ) : ℝ) := min_le_left _ _
    simp only [e0, p]; linarith [S0.1]
  have m1 : 3 * m ≤ e1 := by
    have : m ≤ ((stepLo L H sa sb 1 : ℚ) : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
    simp only [e1, p]; linarith [S1.1]
  have m2 : 3 * m ≤ e2 := by
    have : m ≤ ((stepLo L H sa sb 2 : ℚ) : ℝ) := (min_le_right _ _).trans (min_le_right _ _)
    simp only [e2, p]; linarith [S2.1]
  have M0 : e0 ≤ 3 * M := by
    have : ((stepHi L H sa sb 0 : ℚ) : ℝ) ≤ M := le_max_left _ _
    simp only [e0, p]; linarith [S0.2]
  have M1 : e1 ≤ 3 * M := by
    have : ((stepHi L H sa sb 1 : ℚ) : ℝ) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    simp only [e1, p]; linarith [S1.2]
  have M2 : e2 ≤ 3 * M := by
    have : ((stepHi L H sa sb 2 : ℚ) : ℝ) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    simp only [e2, p]; linarith [S2.2]
  have mn : 3 * m ≤ min e0 (min e1 e2) := le_min m0 (le_min m1 m2)
  have mx : max e0 (max e1 e2) ≤ 3 * M := max_le M0 (max_le M1 M2)
  have avg1 : 3 * m ≤ (qb e0 e1 e2 σv σv + qb e0 e1 e2 σu σv + qb e0 e1 e2 σu σu) / 3 := by
    linarith [hA.1, hB.1, hC.1]
  have avg2 : (qb e0 e1 e2 σv σv + qb e0 e1 e2 σu σv + qb e0 e1 e2 σu σu) / 3 ≤ 3 * M := by
    linarith [hA.2, hB.2, hC.2]
  have hk : 0 ≤ (v - u) / ((yb : ℝ) - ya) := div_nonneg (by linarith) hd.le
  rw [key, hlo, hhi]
  have r1 : 3 * m / ((yb : ℝ) - ya) * (v - u) = (v - u) / ((yb : ℝ) - ya) * (3 * m) := by
    field_simp
  have r2 : 3 * M / ((yb : ℝ) - ya) * (v - u) = (v - u) / ((yb : ℝ) - ya) * (3 * M) := by
    field_simp
  rw [r1, r2]
  exact ⟨mul_le_mul_of_nonneg_left avg1 hk, mul_le_mul_of_nonneg_left avg2 hk⟩

/-! ### Ranges of the control values, from the rows -/

/-- Where `y` is between the rows `r` (0) and `q` (1), as a fraction. -/
def yf (r q : Row) (y : ℚ) : ℚ := (y - r.1) / (q.1 - r.1)

/-- Lows of the four control values of the piece between rows `r` and `q`, for `x` from `xa` to
`xb`, from range functions `lo`, `hi` of curve tables (of values, or of slopes along `x`). -/
def kL (lo hi : List Pt → ℚ → ℚ → ℚ) (r q : Row) (xa xb : ℚ) (j : ℕ) : ℚ :=
  match j with
  | 0 => lo r.2.1 xa xb
  | 1 => lo r.2.1 xa xb + (q.1 - r.1) * lo r.2.2 xa xb / 3
  | 2 => lo q.2.1 xa xb - (q.1 - r.1) * hi q.2.2 xa xb / 3
  | _ => lo q.2.1 xa xb

/-- Highs of the four control values (see `kL`). -/
def kH (lo hi : List Pt → ℚ → ℚ → ℚ) (r q : Row) (xa xb : ℚ) (j : ℕ) : ℚ :=
  match j with
  | 0 => hi r.2.1 xa xb
  | 1 => hi r.2.1 xa xb + (q.1 - r.1) * hi r.2.2 xa xb / 3
  | 2 => hi q.2.1 xa xb - (q.1 - r.1) * lo q.2.2 xa xb / 3
  | _ => hi q.2.1 xa xb

/-- The four control values of a piece, from four curve values `v0`, `d0` (row `r`) and `v1`,
`d1` (row `q`) and the height `h` of the piece. -/
noncomputable def ctlOf (h v0 d0 v1 d1 : ℝ) (j : ℕ) : ℝ :=
  match j with
  | 0 => v0
  | 1 => v0 + h * d0 / 3
  | 2 => v1 - h * d1 / 3
  | _ => v1

lemma ctl_eq (r q : Row) (x : ℝ) (j : ℕ) :
    ctl r q x j = ctlOf ((q.1 : ℝ) - r.1) (val r x) (dy r x) (val q x) (dy q x) j := by
  rcases j with _ | _ | _ | j <;> simp [ctl, ctlOf]

/-- Control values built from curve values in their ranges lie in the ranges `kL`, `kH`. -/
lemma ctlOf_in {lo hi : List Pt → ℚ → ℚ → ℚ} {r q : Row} (hrq : r.1 < q.1) {xa xb : ℚ}
    {v0 d0 v1 d1 : ℝ}
    (h0 : (lo r.2.1 xa xb : ℝ) ≤ v0 ∧ v0 ≤ hi r.2.1 xa xb)
    (h1 : (lo r.2.2 xa xb : ℝ) ≤ d0 ∧ d0 ≤ hi r.2.2 xa xb)
    (h2 : (lo q.2.1 xa xb : ℝ) ≤ v1 ∧ v1 ≤ hi q.2.1 xa xb)
    (h3 : (lo q.2.2 xa xb : ℝ) ≤ d1 ∧ d1 ≤ hi q.2.2 xa xb) :
    InK (kL lo hi r q xa xb) (kH lo hi r q xa xb) (ctlOf ((q.1 : ℝ) - r.1) v0 d0 v1 d1) := by
  have hh : (0 : ℝ) ≤ (q.1 : ℝ) - r.1 := sub_nonneg.2 (by exact_mod_cast hrq.le)
  intro j hj
  rcases j with _ | _ | _ | _ | j
  · simpa [kL, kH, ctlOf] using h0
  · simp only [kL, kH, ctlOf]
    push_cast
    constructor <;> nlinarith [h0.1, h0.2, h1.1, h1.2]
  · simp only [kL, kH, ctlOf]
    push_cast
    constructor <;> nlinarith [h2.1, h2.2, h3.1, h3.2]
  · simpa [kL, kH, ctlOf] using h2
  · omega

/-- The value of a two-input curve table, written with any control values `g` of the pieces
and any value `last` above the last row. -/
noncomputable def ev (g : Row → Row → ℕ → ℝ) (last : Row → ℝ) : Rows → ℝ → ℝ
  | [], _ => 0
  | [r], _ => last r
  | r :: q :: rest, y =>
    if y ≤ q.1 then bern (g r q 0) (g r q 1) (g r q 2) (g r q 3) (yfrac r q y)
    else ev g last (q :: rest) y

lemma interp_eq_ev : ∀ (rows : Rows) (x y : ℝ),
    interp rows x y = ev (fun r q j => ctl r q x j) (fun r => val r x) rows y
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | r :: q :: rest, x, y => by
    simp only [interp, ev, seg2]
    split_ifs
    · rfl
    · exact interp_eq_ev (q :: rest) x y

/-- A lower bound of the value of `ev` for `y` from `a` to `b`, when the control values of each
piece lie in the ranges `L`, `H`. -/
def recLo (L H : Row → Row → ℕ → ℚ) : Rows → ℚ → ℚ → ℚ
  | r :: q :: rest, a, b =>
    if b ≤ q.1 then hullLo (L r q) (H r q) (yf r q a) (yf r q b)
    else if q.1 < a then recLo L H (q :: rest) a b
    else min (hullLo (L r q) (H r q) (yf r q a) (yf r q q.1)) (recLo L H (q :: rest) q.1 b)
  | _, _, _ => 0

/-- An upper bound of the value of `ev` (see `recLo`). -/
def recHi (L H : Row → Row → ℕ → ℚ) : Rows → ℚ → ℚ → ℚ
  | r :: q :: rest, a, b =>
    if b ≤ q.1 then hullHi (L r q) (H r q) (yf r q a) (yf r q b)
    else if q.1 < a then recHi L H (q :: rest) a b
    else max (hullHi (L r q) (H r q) (yf r q a) (yf r q q.1)) (recHi L H (q :: rest) q.1 b)
  | _, _, _ => 0

lemma cast_yf (r q : Row) (y : ℚ) : ((yf r q y : ℚ) : ℝ) = yfrac r q (y : ℝ) := by
  simp [yf, yfrac]

lemma yfrac_mono (r q : Row) (hrq : r.1 < q.1) {u v : ℝ} (h : u ≤ v) :
    yfrac r q u ≤ yfrac r q v := by
  have hd : (0 : ℝ) < (q.1 : ℝ) - r.1 := sub_pos.2 (by exact_mod_cast hrq)
  simp only [yfrac]
  exact div_le_div_of_nonneg_right (by linarith) hd.le

/-- **`ev` stays between `recLo` and `recHi`** for `y` from `a` to `b`, when every piece's
control values lie in their ranges and `b` is not above the last row. -/
theorem ev_mem {L H : Row → Row → ℕ → ℚ} {g : Row → Row → ℕ → ℝ} {last : Row → ℝ} :
    ∀ (r q : Row) (rest : Rows), (r :: q :: rest).IsChain (fun r q => r.1 < q.1) →
      (r :: q :: rest).IsChain (fun r q => InK (L r q) (H r q) (g r q)) →
      ∀ {a b : ℚ} {y : ℝ}, (a : ℝ) ≤ y → y ≤ b → (∀ s ∈ (q :: rest).getLast?, b ≤ s.1) →
      ((recLo L H (r :: q :: rest) a b : ℚ) : ℝ) ≤ ev g last (r :: q :: rest) y ∧
        ev g last (r :: q :: rest) y ≤ ((recHi L H (r :: q :: rest) a b : ℚ) : ℝ)
  | r, q, rest, hs, hk, a, b, y, hay, hyb, hlast => by
    have hrq : r.1 < q.1 := (List.isChain_cons_cons.1 hs).1
    have hK : InK (L r q) (H r q) (g r q) := (List.isChain_cons_cons.1 hk).1
    have hs' := (List.isChain_cons_cons.1 hs).2
    have hk' := (List.isChain_cons_cons.1 hk).2
    -- The piece between `r` and `q`, for `y` from `a'` to `b'`.
    have piece : ∀ a' b' : ℚ, (a' : ℝ) ≤ y → y ≤ b' →
        ((hullLo (L r q) (H r q) (yf r q a') (yf r q b') : ℚ) : ℝ) ≤
          bern (g r q 0) (g r q 1) (g r q 2) (g r q 3) (yfrac r q y) ∧
        bern (g r q 0) (g r q 1) (g r q 2) (g r q 3) (yfrac r q y) ≤
          ((hullHi (L r q) (H r q) (yf r q a') (yf r q b') : ℚ) : ℝ) := by
      intro a' b' h1 h2
      have hab : (a' : ℝ) ≤ b' := h1.trans h2
      have hab' : yf r q a' ≤ yf r q b' := by
        have := yfrac_mono r q hrq hab
        rw [← cast_yf, ← cast_yf] at this
        exact_mod_cast this
      refine hull_mem hK hab' ?_ ?_
      · rw [cast_yf]; exact yfrac_mono r q hrq h1
      · rw [cast_yf]; exact yfrac_mono r q hrq h2
    -- Past `q`, the rest of the table.
    have tail : (q.1 : ℝ) < y → ∀ a' : ℚ, (a' : ℝ) ≤ y →
        ((recLo L H (q :: rest) a' b : ℚ) : ℝ) ≤ ev g last (q :: rest) y ∧
          ev g last (q :: rest) y ≤ ((recHi L H (q :: rest) a' b : ℚ) : ℝ) := by
      intro hqy a' ha'
      match rest, hs', hk', hlast with
      | [], _, _, hl =>
        have : b ≤ q.1 := hl q (by simp)
        have : (b : ℝ) ≤ q.1 := by exact_mod_cast this
        linarith
      | s :: rest', hs'', hk'', hl =>
        exact ev_mem q s rest' hs'' hk'' ha' hyb (by simpa using hl)
    simp only [recLo, recHi, ev]
    by_cases hb : b ≤ q.1
    · have hyq : y ≤ q.1 := hyb.trans (by exact_mod_cast hb)
      simp only [hb, ite_true, hyq]
      exact piece a b hay hyb
    · simp only [hb, ite_false]
      by_cases ha : q.1 < a
      · have hqy : (q.1 : ℝ) < y := lt_of_lt_of_le (by exact_mod_cast ha) hay
        simp only [ha, ite_true, not_le.2 hqy, ite_false]
        exact tail hqy a hay
      · simp only [ha, ite_false]
        by_cases hyq : y ≤ q.1
        · simp only [hyq, ite_true]
          have := piece a q.1 hay hyq
          push_cast
          exact ⟨(min_le_left _ _).trans this.1, this.2.trans (le_max_left _ _)⟩
        · simp only [hyq, ite_false]
          have hqy : (q.1 : ℝ) < y := not_le.1 hyq
          have := tail hqy q.1 hqy.le
          push_cast
          exact ⟨(min_le_right _ _).trans this.1, this.2.trans (le_max_right _ _)⟩

/-! ### The value on a box -/

/-- The rows have increasing `y`, and every row's curves are sorted: the pieces are well made. -/
lemma sorted_rows {rows : Rows} (hs : Sorted rows) : rows.IsChain (fun r q => r.1 < q.1) := hs.1

/-- A lower bound of the value on the box `[xa, xb] × [ya, yb]`. -/
def vLo (rows : Rows) (xa xb ya yb : ℚ) : ℚ :=
  recLo (fun r q => kL Curve.rangeLo Curve.rangeHi r q xa xb)
    (fun r q => kH Curve.rangeLo Curve.rangeHi r q xa xb) rows ya yb

/-- An upper bound of the value on the box. -/
def vHi (rows : Rows) (xa xb ya yb : ℚ) : ℚ :=
  recHi (fun r q => kL Curve.rangeLo Curve.rangeHi r q xa xb)
    (fun r q => kH Curve.rangeLo Curve.rangeHi r q xa xb) rows ya yb

/-- For `x` from `xa` to `xb`, every piece's control values lie in the value ranges. -/
lemma ctl_chain {xa xb : ℚ} {x : ℝ} (hxa : (xa : ℝ) ≤ x) (hxb : x ≤ xb) :
    ∀ {rows : Rows}, Sorted rows →
      rows.IsChain (fun r q => InK (kL Curve.rangeLo Curve.rangeHi r q xa xb)
        (kH Curve.rangeLo Curve.rangeHi r q xa xb) (fun j => ctl r q x j))
  | [], _ => List.IsChain.nil
  | [_], _ => List.isChain_singleton _
  | r :: q :: rest, hs => by
    have hrq : r.1 < q.1 := (List.isChain_cons_cons.1 hs.1).1
    have hs' : Sorted (q :: rest) :=
      ⟨(List.isChain_cons_cons.1 hs.1).2, fun t ht => hs.2 t (List.mem_cons_of_mem _ ht)⟩
    have sr := hs.2 r (by simp)
    have sq := hs.2 q (by simp)
    have m : ∀ (pts : List Pt), Curve.Sorted pts →
        ((Curve.rangeLo pts xa xb : ℚ) : ℝ) ≤ Curve.interp pts x ∧
          Curve.interp pts x ≤ ((Curve.rangeHi pts xa xb : ℚ) : ℝ) := by
      intro pts hp
      rw [Curve.cast_rangeLo, Curve.cast_rangeHi]
      exact Curve.mem_range pts hp hxa hxb
    refine List.IsChain.cons_cons ?_ (ctl_chain hxa hxb hs')
    have e : (fun j => ctl r q x j) =
        ctlOf ((q.1 : ℝ) - r.1) (val r x) (dy r x) (val q x) (dy q x) := by
      funext j; exact ctl_eq r q x j
    rw [e]
    exact ctlOf_in hrq (m _ sr.1) (m _ sr.2) (m _ sq.1) (m _ sq.2)

/-- The last row's `y` is at least `b`. -/
def UpTo (rows : Rows) (b : ℚ) : Prop := ∀ s ∈ rows.getLast?, b ≤ s.1

/-- **On the box, the value lies between `vLo` and `vHi`**, for a table of at least two rows
whose last row is not below `yb`. -/
theorem mem_range {rows : Rows} (hs : Sorted rows) (h2 : 2 ≤ rows.length) {xa xb ya yb : ℚ}
    (hup : UpTo rows yb) {x y : ℝ} (hxa : (xa : ℝ) ≤ x) (hxb : x ≤ xb) (hya : (ya : ℝ) ≤ y)
    (hyb : y ≤ yb) :
    ((vLo rows xa xb ya yb : ℚ) : ℝ) ≤ interp rows x y ∧
      interp rows x y ≤ ((vHi rows xa xb ya yb : ℚ) : ℝ) := by
  match rows, hs, h2, hup with
  | r :: q :: rest, hs, _, hup =>
    rw [interp_eq_ev]
    exact ev_mem r q rest hs.1 (ctl_chain hxa hxb hs) hya hyb (by simpa [UpTo] using hup)

/-! ### Slopes along `x` -/

/-- A lower bound of the slope along `x` on the box `[xa, xb] × [ya, yb]`. -/
def xsLo (rows : Rows) (xa xb ya yb : ℚ) : ℚ :=
  recLo (fun r q => kL Curve.sLo Curve.sHi r q xa xb)
    (fun r q => kH Curve.sLo Curve.sHi r q xa xb) rows ya yb

/-- An upper bound of the slope along `x` on the box. -/
def xsHi (rows : Rows) (xa xb ya yb : ℚ) : ℚ :=
  recHi (fun r q => kL Curve.sLo Curve.sHi r q xa xb)
    (fun r q => kH Curve.sLo Curve.sHi r q xa xb) rows ya yb

/-- The difference of two `ev` with the same rows is `k` times an `ev` of the differences
divided by `k`. -/
lemma ev_sub {k : ℝ} (hk : k ≠ 0) (g1 g2 : Row → Row → ℕ → ℝ) (l1 l2 : Row → ℝ) :
    ∀ (rows : Rows) (y : ℝ), ev g1 l1 rows y - ev g2 l2 rows y =
      k * ev (fun r q j => (g1 r q j - g2 r q j) / k) (fun r => (l1 r - l2 r) / k) rows y
  | [], _ => by simp [ev]
  | [r], _ => by simp only [ev]; field_simp
  | r :: q :: rest, y => by
    simp only [ev]
    split_ifs
    · simp only [bern]; field_simp; ring
    · exact ev_sub hk g1 g2 l1 l2 (q :: rest) y

lemma ctlOf_sub {k : ℝ} (hk : k ≠ 0) (h a0 b0 a1 b1 a0' b0' a1' b1' : ℝ) (j : ℕ) :
    (ctlOf h a0 b0 a1 b1 j - ctlOf h a0' b0' a1' b1' j) / k =
      ctlOf h ((a0 - a0') / k) ((b0 - b0') / k) ((a1 - a1') / k) ((b1 - b1') / k) j := by
  rcases j with _ | _ | _ | j <;> simp only [ctlOf] <;> field_simp <;> ring

/-- For `u < v` from `xa` to `xb`, the changes of the control values per unit of `x` lie in the
slope ranges. -/
lemma dctl_chain {xa xb : ℚ} {u v : ℝ} (hxa : (xa : ℝ) ≤ u) (huv : u < v) (hxb : v ≤ xb) :
    ∀ {rows : Rows}, Sorted rows →
      rows.IsChain (fun r q => InK (kL Curve.sLo Curve.sHi r q xa xb)
        (kH Curve.sLo Curve.sHi r q xa xb) (fun j => (ctl r q v j - ctl r q u j) / (v - u)))
  | [], _ => List.IsChain.nil
  | [_], _ => List.isChain_singleton _
  | r :: q :: rest, hs => by
    have hrq : r.1 < q.1 := (List.isChain_cons_cons.1 hs.1).1
    have hs' : Sorted (q :: rest) :=
      ⟨(List.isChain_cons_cons.1 hs.1).2, fun t ht => hs.2 t (List.mem_cons_of_mem _ ht)⟩
    have sr := hs.2 r (by simp)
    have sq := hs.2 q (by simp)
    have hk : (0 : ℝ) < v - u := sub_pos.2 huv
    have m : ∀ (pts : List Pt), Curve.Sorted pts →
        ((Curve.sLo pts xa xb : ℚ) : ℝ) ≤ (Curve.interp pts v - Curve.interp pts u) / (v - u) ∧
          (Curve.interp pts v - Curve.interp pts u) / (v - u) ≤
            ((Curve.sHi pts xa xb : ℚ) : ℝ) := by
      intro pts hp
      rw [Curve.cast_sLo, Curve.cast_sHi]
      have c := Curve.chord_on pts hp hxa huv.le hxb
      exact ⟨(le_div_iff₀ hk).2 c.1, (div_le_iff₀ hk).2 c.2⟩
    refine List.IsChain.cons_cons ?_ (dctl_chain hxa huv hxb hs')
    have e : (fun j => (ctl r q v j - ctl r q u j) / (v - u)) =
        ctlOf ((q.1 : ℝ) - r.1) ((val r v - val r u) / (v - u)) ((dy r v - dy r u) / (v - u))
          ((val q v - val q u) / (v - u)) ((dy q v - dy q u) / (v - u)) := by
      funext j
      rw [ctl_eq, ctl_eq, ctlOf_sub hk.ne']
    rw [e]
    exact ctlOf_in hrq (m _ sr.1) (m _ sr.2) (m _ sq.1) (m _ sq.2)

/-- **Along `x`, the value rises by between `xsLo` and `xsHi` per unit** on the box, for a table
of at least two rows whose last row is not below `yb`. -/
theorem x_chord {rows : Rows} (hs : Sorted rows) (h2 : 2 ≤ rows.length) {xa xb ya yb : ℚ}
    (hup : UpTo rows yb) {u v y : ℝ} (hxa : (xa : ℝ) ≤ u) (huv : u ≤ v) (hxb : v ≤ xb)
    (hya : (ya : ℝ) ≤ y) (hyb : y ≤ yb) :
    ((xsLo rows xa xb ya yb : ℚ) : ℝ) * (v - u) ≤ interp rows v y - interp rows u y ∧
      interp rows v y - interp rows u y ≤ ((xsHi rows xa xb ya yb : ℚ) : ℝ) * (v - u) := by
  rcases huv.eq_or_lt with he | hlt
  · subst he; simp
  match rows, hs, h2, hup with
  | r :: q :: rest, hs, _, hup =>
    have hk : (0 : ℝ) < v - u := sub_pos.2 hlt
    rw [interp_eq_ev, interp_eq_ev, ev_sub hk.ne']
    have := ev_mem r q rest hs.1 (dctl_chain hxa hlt hxb hs) hya hyb
      (by simpa [UpTo] using hup) (last := fun t => (val t v - val t u) / (v - u))
    simp only [xsLo, xsHi]
    constructor
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_left this.1 hk.le
    · rw [mul_comm (((recHi _ _ _ _ _ : ℚ)) : ℝ)]; exact mul_le_mul_of_nonneg_left this.2 hk.le

/-! ### Slopes along `y` -/

/-- A lower bound of the slope along `y` on the box `[xa, xb] × [a, b]`. -/
def ysLo : Rows → ℚ → ℚ → ℚ → ℚ → ℚ
  | r :: q :: rest, xa, xb, a, b =>
    if b ≤ q.1 then
      pyLo (kL Curve.rangeLo Curve.rangeHi r q xa xb) (kH Curve.rangeLo Curve.rangeHi r q xa xb)
        (yf r q a) (yf r q b) a b
    else if q.1 ≤ a then ysLo (q :: rest) xa xb a b
    else min (pyLo (kL Curve.rangeLo Curve.rangeHi r q xa xb)
        (kH Curve.rangeLo Curve.rangeHi r q xa xb) (yf r q a) (yf r q q.1) a q.1)
      (ysLo (q :: rest) xa xb q.1 b)
  | _, _, _, _, _ => 0

/-- An upper bound of the slope along `y` on the box. -/
def ysHi : Rows → ℚ → ℚ → ℚ → ℚ → ℚ
  | r :: q :: rest, xa, xb, a, b =>
    if b ≤ q.1 then
      pyHi (kL Curve.rangeLo Curve.rangeHi r q xa xb) (kH Curve.rangeLo Curve.rangeHi r q xa xb)
        (yf r q a) (yf r q b) a b
    else if q.1 ≤ a then ysHi (q :: rest) xa xb a b
    else max (pyHi (kL Curve.rangeLo Curve.rangeHi r q xa xb)
        (kH Curve.rangeLo Curve.rangeHi r q xa xb) (yf r q a) (yf r q q.1) a q.1)
      (ysHi (q :: rest) xa xb q.1 b)
  | _, _, _, _, _ => 0

lemma seg2_right (r q : Row) (h : r.1 ≠ q.1) (x : ℝ) : seg2 r q x (q.1 : ℝ) = val q x := by
  have hd : (q.1 : ℝ) - r.1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h.symm)
  simp only [seg2, yfrac, div_self hd, bern, ctl]
  ring

lemma seg2_left (r q : Row) (x : ℝ) : seg2 r q x (r.1 : ℝ) = val r x := by
  simp only [seg2, yfrac, sub_self, zero_div, bern, ctl]
  ring

/-- At the first row's `y`, the table gives that row's value. -/
lemma interp_head (r : Row) (rest : Rows) (h : (r :: rest).IsChain (fun r q => r.1 < q.1))
    (x : ℝ) : interp (r :: rest) x (r.1 : ℝ) = val r x := by
  match rest, h with
  | [], _ => rfl
  | q :: rest', h =>
    have hrq : r.1 < q.1 := (List.isChain_cons_cons.1 h).1
    have : ((r.1 : ℚ) : ℝ) ≤ q.1 := by exact_mod_cast hrq.le
    simp only [interp, this, ite_true]
    exact seg2_left r q x

/-- **Along `y`, the value rises by between `ysLo` and `ysHi` per unit** on the box. -/
theorem y_chord {xa xb : ℚ} {x : ℝ} (hxa : (xa : ℝ) ≤ x) (hxb : x ≤ xb) :
    ∀ (rows : Rows), Sorted rows → ∀ {a b : ℚ} {u v : ℝ}, (a : ℝ) ≤ u → u ≤ v → v ≤ b →
      ((ysLo rows xa xb a b : ℚ) : ℝ) * (v - u) ≤ interp rows x v - interp rows x u ∧
        interp rows x v - interp rows x u ≤ ((ysHi rows xa xb a b : ℚ) : ℝ) * (v - u)
  | [], _, _, _, _, _, _, _, _ => by simp [ysLo, ysHi, interp]
  | [_], _, _, _, _, _, _, _, _ => by simp [ysLo, ysHi, interp]
  | r :: q :: rest, hs, a, b, u, v, hau, huv, hvb => by
    have hrq : r.1 < q.1 := (List.isChain_cons_cons.1 hs.1).1
    have hs' : Sorted (q :: rest) :=
      ⟨(List.isChain_cons_cons.1 hs.1).2, fun t ht => hs.2 t (List.mem_cons_of_mem _ ht)⟩
    have hne : r.1 ≠ q.1 := hrq.ne
    have hh : (0 : ℚ) < q.1 - r.1 := sub_pos.2 hrq
    have hK := (List.isChain_cons_cons.1 (ctl_chain hxa hxb hs)).1
    have tail_eq : ∀ s : ℝ, (q.1 : ℝ) ≤ s →
        interp (r :: q :: rest) x s = interp (q :: rest) x s := by
      intro s hsq
      simp only [interp]
      split_ifs with h
      · have : s = q.1 := le_antisymm h hsq
        rw [this, seg2_right _ _ hne, interp_head q rest hs'.1]
      · rfl
    have head_eq : ∀ s : ℝ, s ≤ q.1 → interp (r :: q :: rest) x s = seg2 r q x s := by
      intro s hsq; simp only [interp, hsq, ↓reduceIte]
    -- The piece between `r` and `q` on `[a', b']`.
    have piece : ∀ a' b' : ℚ, ∀ {u' v' : ℝ}, (a' : ℝ) ≤ u' → u' ≤ v' → v' ≤ b' →
        ((pyLo (kL Curve.rangeLo Curve.rangeHi r q xa xb)
          (kH Curve.rangeLo Curve.rangeHi r q xa xb) (yf r q a') (yf r q b') a' b' : ℚ) : ℝ) *
            (v' - u') ≤ seg2 r q x v' - seg2 r q x u' ∧
        seg2 r q x v' - seg2 r q x u' ≤ ((pyHi (kL Curve.rangeLo Curve.rangeHi r q xa xb)
          (kH Curve.rangeLo Curve.rangeHi r q xa xb) (yf r q a') (yf r q b') a' b' : ℚ) : ℝ) *
            (v' - u') := by
      intro a' b' u' v' h1 h2 h3
      have := part_y hK (y0 := r.1) hh h1 h2 h3
      have e : ∀ t : ℝ, seg2 r q x t = bern (ctl r q x 0) (ctl r q x 1) (ctl r q x 2)
          (ctl r q x 3) ((t - ((r.1 : ℚ) : ℝ)) / (((q.1 - r.1 : ℚ)) : ℝ)) := by
        intro t; simp only [seg2, yfrac]; push_cast; rfl
      rw [e, e]
      exact this
    simp only [ysLo, ysHi]
    split_ifs with h1 h2
    · rw [head_eq v (hvb.trans (by exact_mod_cast h1)),
        head_eq u ((huv.trans hvb).trans (by exact_mod_cast h1))]
      exact piece a b hau huv hvb
    · have h2' : (q.1 : ℝ) ≤ a := by exact_mod_cast h2
      rw [tail_eq v (h2'.trans (hau.trans huv)), tail_eq u (h2'.trans hau)]
      exact y_chord hxa hxb (q :: rest) hs' hau huv hvb
    · rw [not_le] at h1 h2
      have h1' : (q.1 : ℝ) < b := by exact_mod_cast h1
      have h2' : (a : ℝ) < q.1 := by exact_mod_cast h2
      have hw : 0 ≤ v - u := sub_nonneg.2 huv
      by_cases hv : v ≤ q.1
      · rw [head_eq v hv, head_eq u (huv.trans hv)]
        have := piece a q.1 hau huv hv
        constructor
        · push_cast at this ⊢
          nlinarith [min_le_left ((pyLo (kL Curve.rangeLo Curve.rangeHi r q xa xb)
            (kH Curve.rangeLo Curve.rangeHi r q xa xb) (yf r q a) (yf r q q.1) a q.1 : ℚ) : ℝ)
            ((ysLo (q :: rest) xa xb q.1 b : ℚ) : ℝ)]
        · push_cast at this ⊢
          nlinarith [le_max_left ((pyHi (kL Curve.rangeLo Curve.rangeHi r q xa xb)
            (kH Curve.rangeLo Curve.rangeHi r q xa xb) (yf r q a) (yf r q q.1) a q.1 : ℚ) : ℝ)
            ((ysHi (q :: rest) xa xb q.1 b : ℚ) : ℝ)]
      · rw [not_le] at hv
        by_cases hu : (q.1 : ℝ) ≤ u
        · rw [tail_eq v (hu.trans huv), tail_eq u hu]
          have := y_chord hxa hxb (q :: rest) hs' hu huv hvb
          constructor
          · push_cast at this ⊢
            nlinarith [min_le_right ((pyLo (kL Curve.rangeLo Curve.rangeHi r q xa xb)
              (kH Curve.rangeLo Curve.rangeHi r q xa xb) (yf r q a) (yf r q q.1) a q.1 : ℚ) : ℝ)
              ((ysLo (q :: rest) xa xb q.1 b : ℚ) : ℝ)]
          · push_cast at this ⊢
            nlinarith [le_max_right ((pyHi (kL Curve.rangeLo Curve.rangeHi r q xa xb)
              (kH Curve.rangeLo Curve.rangeHi r q xa xb) (yf r q a) (yf r q q.1) a q.1 : ℚ) : ℝ)
              ((ysHi (q :: rest) xa xb q.1 b : ℚ) : ℝ)]
        · rw [not_le] at hu
          have A := piece a q.1 hau hu.le (le_refl ((q.1 : ℚ) : ℝ))
          have B := y_chord hxa hxb (q :: rest) hs' (le_refl ((q.1 : ℚ) : ℝ)) hv.le hvb
          rw [← head_eq ((q.1 : ℚ) : ℝ) le_rfl, ← head_eq u hu.le] at A
          rw [← tail_eq v hv.le, ← tail_eq ((q.1 : ℚ) : ℝ) le_rfl] at B
          set P := ((pyLo (kL Curve.rangeLo Curve.rangeHi r q xa xb)
            (kH Curve.rangeLo Curve.rangeHi r q xa xb) (yf r q a) (yf r q q.1) a q.1 : ℚ) : ℝ)
          set P' := ((pyHi (kL Curve.rangeLo Curve.rangeHi r q xa xb)
            (kH Curve.rangeLo Curve.rangeHi r q xa xb) (yf r q a) (yf r q q.1) a q.1 : ℚ) : ℝ)
          set Q := ((ysLo (q :: rest) xa xb q.1 b : ℚ) : ℝ)
          set Q' := ((ysHi (q :: rest) xa xb q.1 b : ℚ) : ℝ)
          have w1 : 0 ≤ ((q.1 : ℚ) : ℝ) - u := by linarith
          have w2 : 0 ≤ v - ((q.1 : ℚ) : ℝ) := by linarith
          have m1 : min P Q * (((q.1 : ℚ) : ℝ) - u) ≤ P * (((q.1 : ℚ) : ℝ) - u) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) w1
          have m2 : min P Q * (v - ((q.1 : ℚ) : ℝ)) ≤ Q * (v - ((q.1 : ℚ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) w2
          have M1 : P' * (((q.1 : ℚ) : ℝ) - u) ≤ max P' Q' * (((q.1 : ℚ) : ℝ) - u) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) w1
          have M2 : Q' * (v - ((q.1 : ℚ) : ℝ)) ≤ max P' Q' * (v - ((q.1 : ℚ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) w2
          push_cast
          constructor
          · nlinarith [A.1, B.1]
          · nlinarith [A.2, B.2]

/-! ### No jumps -/

/-- **The table has no jumps**: its value is continuous in both inputs together. -/
theorem continuous_interp : ∀ (rows : Rows), Sorted rows →
    Continuous fun z : ℝ × ℝ => interp rows z.1 z.2
  | [], _ => continuous_const
  | [r], hs => (Curve.continuous_interp r.2.1 (hs.2 r (by simp)).1).comp
      (continuous_fst (X := ℝ) (Y := ℝ))
  | r :: q :: rest, hs => by
    have hrq : r.1 < q.1 := (List.isChain_cons_cons.1 hs.1).1
    have hs' : Sorted (q :: rest) :=
      ⟨(List.isChain_cons_cons.1 hs.1).2, fun t ht => hs.2 t (List.mem_cons_of_mem _ ht)⟩
    have hne : r.1 ≠ q.1 := hrq.ne
    have cv : ∀ t ∈ r :: q :: rest, Continuous fun z : ℝ × ℝ => val t z.1 := fun t ht =>
      (Curve.continuous_interp t.2.1 (hs.2 t ht).1).comp (continuous_fst (X := ℝ) (Y := ℝ))
    have cd : ∀ t ∈ r :: q :: rest, Continuous fun z : ℝ × ℝ => dy t z.1 := fun t ht =>
      (Curve.continuous_interp t.2.2 (hs.2 t ht).2).comp (continuous_fst (X := ℝ) (Y := ℝ))
    have vr := cv r (by simp)
    have vq := cv q (by simp)
    have dr := cd r (by simp)
    have dq := cd q (by simp)
    simp only [interp]
    refine Continuous.if_le ?_ (continuous_interp (q :: rest) hs') continuous_snd
      continuous_const ?_
    · simp only [seg2, ctl, yfrac, bern]
      fun_prop
    · intro z hz
      rw [hz, seg2_right _ _ hne, interp_head q rest hs'.1]

/-! ### Covering the box -/

/-- The table covers the box `[xa, xb] × [ya, yb]`: at least two rows, the rows span `[ya, yb]`,
and both curves of every row span `[xa, xb]` (so nothing is read outside the table). -/
def covers (rows : Rows) (xa xb ya yb : ℚ) : Bool :=
  decide (2 ≤ rows.length) &&
    (match rows.head? with
      | some r => decide (r.1 ≤ ya)
      | none => false) &&
    (match rows.getLast? with
      | some r => decide (yb ≤ r.1)
      | none => false) &&
    rows.all fun r => Curve.covers r.2.1 xa xb && Curve.covers r.2.2 xa xb

lemma covers_spec {rows : Rows} {xa xb ya yb : ℚ} (h : covers rows xa xb ya yb = true) :
    2 ≤ rows.length ∧ UpTo rows yb := by
  simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h2, -⟩, hl⟩, -⟩ := h
  refine ⟨h2, fun s hs => ?_⟩
  rw [hs] at hl
  simpa using hl

end Curve2

end Englib
