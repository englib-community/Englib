/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Float.Expr.Defs
public import Englib.Core.Float.Cholesky

/-!
# Rounding in formulas

A formula (a straight-line program of additions, subtractions, products, quotients, fused
multiply-adds, square roots and negations on given inputs, `ENode`) run in floating point: a
bound on the distance from its computed result to its exact result, for every run in which each
operation rounds its exact result with the model `F` (`Float.Rounds`), and **gives it unchanged
when it is a number of the format** (`RoundsE`): what every IEEE 754 rounding does
(`Float.roundsE_roundDirRaw`), with flushing to zero (`Float.roundsE_flush`) or double rounding
(`Float.roundsE_twice`).

The checker follows the formula with a reference value `c` for each step (its exact result in
fractions, square roots apart), a bound `a` on the distance from the computed value to `c` and a
bound `r` from the exact value (a real number) to `c`. An operation whose operands are computed
exactly and whose exact result is a number of the format adds no error: this is how the checker
sees that a subtraction of nearby numbers is exact (Sterbenz's lemma, on the given inputs), and
why a formula arranged to avoid cancellation, such as Kahan's for the area of a needle-like
triangle, gets a small bound where Heron's formula gets a large one.

## Main definitions

* `Float.RoundsE`: the model of one rounded operation, with exact results kept.
* `Float.EStep`, `Float.ERun`: a step and a run of a formula in floating point.
* `Float.EOp.evalR`, `Float.eExact`: the exact values, over the reals.

## Main statements

* `Float.roundsE_roundDirRaw`, `Float.roundsE_flush`, `Float.roundsE_twice`,
  `Float.RoundsE.twice_left`: the IEEE 754 roundings satisfy the model.
* `Float.EOp.rad_spec`: the distance of an operation's result from its reference value.
* `Float.exprErrUp_spec`: **every run of the formula is within the bound of its exact result.**

## Implementation notes

Signed zeros, infinities and NaNs are not modelled: the checker requires every result to stay
below the largest finite number, every divisor away from zero and every square root of a
positive number.

## Summary

- Contents: the rounding error of a formula (additions, subtractions, products, quotients, fused
  multiply-adds, square roots) on given inputs, in floating point, exact steps detected
- Results: every run in the format is within the checker's bound of the exact result

## Field

400299 (Numerical and computational mathematics not elsewhere classified)

## Tags

floating point, rounding error, IEEE 754, cancellation, Sterbenz lemma, formula, square root
-/

@[expose] public section

namespace Englib

namespace Float

/-! ### The model -/

/-- `y` may be the result of rounding the exact result `x` of an operation: within the model `F`
(`Rounds`), and equal to `x` when `x` is a number of the format (`ex x`, `Binary.isExact`). -/
def RoundsE (F : Fmt) (ex : ℚ → Bool) (x y : ℚ) : Prop := Rounds F x y ∧ (ex x = true → y = x)

/-- An integer is rounded to itself in every direction. -/
lemma toInt_intCast (d : Dir) (n : ℤ) : d.toInt (n : ℚ) = n := by
  have fl : ∀ m : ℤ, Rat.floor (m : ℚ) = m := fun m => by
    have h1 := Binary.rfloor_le (m : ℚ)
    have h2 := Binary.lt_rfloor_add_one (m : ℚ)
    have a : Rat.floor (m : ℚ) ≤ m := by exact_mod_cast h1
    have b : m < Rat.floor (m : ℚ) + 1 := by exact_mod_cast h2
    omega
  cases d with
  | tiesToEven =>
    simp only [Dir.toInt, rne, fl, sub_self]
    norm_num
  | towardPositive =>
    simp only [Dir.toInt]
    rw [show -(n : ℚ) = ((-n : ℤ) : ℚ) by push_cast; ring, fl]
    ring
  | towardNegative => simp only [Dir.toInt, fl]
  | towardZero =>
    simp only [Dir.toInt]
    split_ifs
    · rw [show -(n : ℚ) = ((-n : ℤ) : ℚ) by push_cast; ring, fl]
      ring
    · exact fl n

/-- **A number of the format is rounded to itself**, in every direction. -/
theorem roundDirRaw_of_isExact (B : Binary) {fl : Bool} {x : ℚ} (h : B.isExact fl x = true)
    (d : Dir) : B.roundDirRaw d x = x := by
  simp only [Binary.isExact, Bool.and_eq_true, beq_iff_eq] at h
  have hq := (Rat.den_eq_one_iff _).1 h.1.1
  unfold Binary.roundDirRaw
  dsimp only
  rw [← hq, toInt_intCast, hq]
  exact div_mul_cancel₀ x (pow2_pos _).ne'

/-- **Every rounding direction satisfies the model with exact results kept**, for any flag
`fl` of the exactness test. -/
theorem roundsE_roundDirRaw {p emax : ℕ} (hp : 1 ≤ p) (d : Dir) (fl : Bool) (x : ℚ) :
    RoundsE ((Fmt.binary p emax).withDir d) (Binary.isExact ⟨p, emax⟩ fl) x
      ((Binary.mk p emax).roundDirRaw d x) :=
  ⟨rounds_roundDirRaw hp d x, fun h => roundDirRaw_of_isExact _ h d⟩

/-- **Flushing to zero** satisfies the model of `Fmt.flush`, with the exactness test that keeps
only zero and normal numbers. -/
theorem roundsE_flush (B : Binary) (hp : 1 ≤ B.p) (d : Dir) {x y : ℚ}
    (h : y = B.roundDirRaw d x ∨
      y = 0 ∧ (|x| < B.minNormal ∨ |B.roundDirRaw d x| < B.minNormal)) :
    RoundsE ((B.fmt.withDir d).flush B.minNormal) (B.isExact true) x y := by
  refine ⟨rounds_flush B hp d h, fun hx => ?_⟩
  have hr := roundDirRaw_of_isExact B hx d
  rw [hr] at h
  simp only [Binary.isExact, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq, Bool.not_true, Bool.false_eq_true, false_or] at hx
  rcases h with h | ⟨rfl, hs⟩
  · exact h
  · rcases hx.2 with h0 | hn
    · exact h0.symm
    · rw [qabs_eq] at hn
      rcases hs with hs | hs <;> exact absurd hn (not_le.2 hs)

/-- **Double rounding** satisfies the model of `Fmt.twice`, with the exactness test of both
formats. -/
theorem roundsE_twice {W F : Fmt} {exW exF : ℚ → Bool} (hW : 0 ≤ W.u) (hF : 0 ≤ F.u)
    {x y z : ℚ} (h₁ : RoundsE W exW x y) (h₂ : RoundsE F exF y z) :
    RoundsE (W.twice F) (fun t => exW t && exF t) x z := by
  refine ⟨rounds_twice hW hF h₁.1 h₂.1, fun hx => ?_⟩
  simp only [Bool.and_eq_true] at hx
  have hy := h₁.2 hx.1
  subst hy
  exact h₂.2 hx.2

/-- **Rounded once**, in the wider format only: the model of `Fmt.twice` holds too. -/
theorem RoundsE.twice_left {W F : Fmt} {exW exF : ℚ → Bool} (hW : 0 ≤ W.u) (hWe : 0 ≤ W.eta)
    (hF : 0 ≤ F.u) (hFe : 0 ≤ F.eta) {x y : ℚ} (h : RoundsE W exW x y) :
    RoundsE (W.twice F) (fun t => exW t && exF t) x y :=
  ⟨h.1.twice_left hW hWe hF hFe, fun hx => h.2 (by simp only [Bool.and_eq_true] at hx; exact hx.1)⟩

/-! ### Formulas -/

/-- The exact result of an operation, over the reals. -/
noncomputable def EOp.evalR : EOp → List ℝ → ℝ
  | .add, v => v.getD 0 0 + v.getD 1 0
  | .sub, v => v.getD 0 0 - v.getD 1 0
  | .mul, v => v.getD 0 0 * v.getD 1 0
  | .div, v => v.getD 0 0 / v.getD 1 0
  | .fma, v => v.getD 0 0 * v.getD 1 0 + v.getD 2 0
  | .sqrt, v => Real.sqrt (v.getD 0 0)
  | .neg, v => -v.getD 0 0

/-- One step of a formula run in floating point: `y` may be the computed result of the
operation on the computed values `ys` at its places. Each operation rounds its exact result
(`RoundsE`); the negation is exact; the square root is rounded (`RoundsSqrt`). -/
def EStep (F : Fmt) (ex : ℚ → Bool) (ys : List ℚ) (n : ENode) (y : ℚ) : Prop :=
  match n.op with
  | .neg => y = -(n.args.map fun i => ys.getD i 0).getD 0 0
  | .sqrt => RoundsSqrt F ((n.args.map fun i => ys.getD i 0).getD 0 0) y
  | op => RoundsE F ex (op.evalQ (n.args.map fun i => ys.getD i 0)) y

/-- A run of a formula in floating point: the computed values, the inputs first. -/
inductive ERun (F : Fmt) (ex : ℚ → Bool) : List ℚ → List ENode → List ℚ → Prop
  /-- No more step. -/
  | nil (ys : List ℚ) : ERun F ex ys [] ys
  /-- A step, then the rest. -/
  | cons {ys : List ℚ} {n : ENode} {y : ℚ} {rest : List ENode} {zs : List ℚ} :
      EStep F ex ys n y → ERun F ex (ys ++ [y]) rest zs → ERun F ex ys (n :: rest) zs

/-- The exact values of a formula, over the reals, the inputs first. -/
noncomputable def eExact : List ℝ → List ENode → List ℝ
  | xs, [] => xs
  | xs, n :: rest => eExact (xs ++ [n.op.evalR (n.args.map fun i => xs.getD i 0)]) rest

/-! ### The distance of a result from its reference value -/

/-- The deviation of a product. -/
lemma mul_dev {a b c d r s : ℝ} (ha : |a - c| ≤ r) (hb : |b - d| ≤ s) :
    |a * b - c * d| ≤ |c| * s + |d| * r + r * s := by
  have e : a * b - c * d = c * (b - d) + d * (a - c) + (a - c) * (b - d) := by ring
  rw [e]
  have h1 : |c * (b - d)| ≤ |c| * s := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  have h2 : |d * (a - c)| ≤ |d| * r := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  have h3 : |(a - c) * (b - d)| ≤ r * s := by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  calc _ ≤ |c * (b - d) + d * (a - c)| + |(a - c) * (b - d)| := abs_add_le _ _
    _ ≤ |c * (b - d)| + |d * (a - c)| + |(a - c) * (b - d)| := by
        gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

/-- The deviation of a quotient, the divisor away from zero. -/
lemma div_dev {a b c d r s : ℝ} (ha : |a - c| ≤ r) (hb : |b - d| ≤ s) (hd : 0 < |d| - s) :
    |a / b - c / d| ≤ (r * |d| + |c| * s) / ((|d| - s) * |d|) := by
  have hd0 : 0 < |d| := by linarith [(abs_nonneg _).trans hb]
  have hb0 : |d| - s ≤ |b| := by
    have := abs_sub_abs_le_abs_sub d b
    rw [abs_sub_comm] at this
    linarith
  have hbne : b ≠ 0 := by
    intro h; rw [h, abs_zero] at hb0; linarith
  have hdne : d ≠ 0 := abs_pos.1 hd0
  have e : a / b - c / d = ((a - c) * d - c * (b - d)) / (b * d) := by
    field_simp; ring
  rw [e, abs_div, abs_mul]
  have num : |(a - c) * d - c * (b - d)| ≤ r * |d| + |c| * s := by
    calc _ ≤ |(a - c) * d| + |c * (b - d)| := abs_sub _ _
      _ ≤ r * |d| + |c| * s := by
        rw [abs_mul, abs_mul]
        gcongr
  have den : (|d| - s) * |d| ≤ |b| * |d| := mul_le_mul_of_nonneg_right hb0 hd0.le
  have hpos : 0 < (|d| - s) * |d| := mul_pos hd hd0
  calc _ ≤ (r * |d| + |c| * s) / (|b| * |d|) := by
        rw [div_le_div_iff_of_pos_right (mul_pos (abs_pos.2 hbne) hd0)]; exact num
    _ ≤ _ := by
        have hr : 0 ≤ r := (abs_nonneg _).trans ha
        have hs : 0 ≤ s := (abs_nonneg _).trans hb
        exact div_le_div_of_nonneg_left (by positivity) hpos den

/-- The deviation of a square root from a fraction `z` near `√c`: `z² ≤ c ≤ (z + δ)²`, and
`w ≥ c − ρ ≥ z'² ≥ 0`. -/
lemma sqrt_dev {w : ℝ} {c ρ z δ z' : ℚ} (hw : |w - c| ≤ ρ) (hz : 0 < z) (hδ : 0 ≤ δ)
    (hzc : z * z ≤ c) (hcz : c ≤ (z + δ) * (z + δ)) (hcρ : 0 ≤ c - ρ) (hz'0 : 0 ≤ z')
    (hz' : z' * z' ≤ c - ρ) :
    0 ≤ w ∧ |Real.sqrt w - z| ≤ (ρ / (z + z') + δ : ℚ) := by
  have hwl : ((c - ρ : ℚ) : ℝ) ≤ w := by push_cast; linarith [(abs_le.1 hw).1]
  have hw0 : 0 ≤ w := le_trans (by exact_mod_cast hcρ) hwl
  refine ⟨hw0, ?_⟩
  have hc0 : (0 : ℝ) ≤ c := by
    have : (0 : ℚ) ≤ c := by nlinarith
    exact_mod_cast this
  have z_le : (z : ℝ) ≤ Real.sqrt c := by
    rw [← sqrt_mul_self' hz.le]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hzc)
  have le_zd : Real.sqrt c ≤ (z : ℝ) + δ := by
    have := Real.sqrt_le_sqrt (show (c : ℝ) ≤ ((z + δ : ℚ) : ℝ) * ((z + δ : ℚ) : ℝ) by
      exact_mod_cast hcz)
    rwa [Real.sqrt_mul_self (by exact_mod_cast (show (0 : ℚ) ≤ z + δ by linarith)),
      Rat.cast_add] at this
  have z'_le : (z' : ℝ) ≤ Real.sqrt w := by
    rw [← sqrt_mul_self' hz'0]
    exact Real.sqrt_le_sqrt (le_trans (by exact_mod_cast hz') hwl)
  have hzR : (0 : ℝ) < z := by exact_mod_cast hz
  have hz'R : (0 : ℝ) ≤ z' := by exact_mod_cast hz'0
  have hzz : (0 : ℝ) < z + z' := by linarith
  have hsum : (0 : ℝ) < Real.sqrt w + Real.sqrt c := by linarith
  have hroot : |Real.sqrt w - Real.sqrt c| ≤ (ρ : ℝ) / (z + z') := by
    have key : (Real.sqrt w - Real.sqrt c) * (Real.sqrt w + Real.sqrt c) = w - c := by
      have h1 := Real.mul_self_sqrt hw0
      have h2 := Real.mul_self_sqrt hc0
      ring_nf
      nlinarith [h1, h2]
    rw [le_div_iff₀ hzz]
    calc |Real.sqrt w - Real.sqrt c| * (z + z')
        ≤ |Real.sqrt w - Real.sqrt c| * (Real.sqrt w + Real.sqrt c) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = |w - c| := by rw [← key, abs_mul, abs_of_pos hsum]
      _ ≤ ρ := hw
  have hδc : |Real.sqrt c - z| ≤ δ := by
    rw [abs_le]; constructor <;> linarith
  push_cast
  calc |Real.sqrt w - z| ≤ |Real.sqrt w - Real.sqrt c| + |Real.sqrt c - z| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

/-- **The distance of an operation's result from its reference value**: for operands `w` within
`ρ` of the reference values `c`, the exact result of the operation is within `rad` of
`EOp.center` (and a square root is of a number `≥ 0`). -/
theorem EOp.rad_spec (op : EOp) {w : List ℝ} {c ρ : List ℚ}
    (h : ∀ k, |w.getD k 0 - (c.getD k 0 : ℝ)| ≤ (ρ.getD k 0 : ℝ)) {G : ℚ}
    (hG : op.rad c ρ = some G) :
    |op.evalR w - (op.center c : ℝ)| ≤ G ∧ (op = .sqrt → 0 ≤ w.getD 0 0) := by
  have h0 := h 0
  have h1 := h 1
  cases op with
  | add =>
    simp only [EOp.rad, Option.some.injEq] at hG
    subst hG
    refine ⟨?_, by simp⟩
    simp only [EOp.evalR, EOp.center, EOp.evalQ]
    push_cast
    calc _ = |(w.getD 0 0 - c.getD 0 0) + (w.getD 1 0 - c.getD 1 0)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  | sub =>
    simp only [EOp.rad, Option.some.injEq] at hG
    subst hG
    refine ⟨?_, by simp⟩
    simp only [EOp.evalR, EOp.center, EOp.evalQ]
    push_cast
    calc _ = |(w.getD 0 0 - c.getD 0 0) - (w.getD 1 0 - c.getD 1 0)| := by ring_nf
      _ ≤ _ := (abs_sub _ _).trans (by linarith)
  | mul =>
    simp only [EOp.rad, Option.some.injEq] at hG
    subst hG
    refine ⟨?_, by simp⟩
    simp only [EOp.evalR, EOp.center, EOp.evalQ, qabs_eq]
    push_cast
    exact mul_dev h0 h1
  | fma =>
    simp only [EOp.rad, Option.some.injEq] at hG
    subst hG
    refine ⟨?_, by simp⟩
    simp only [EOp.evalR, EOp.center, EOp.evalQ, qabs_eq]
    push_cast
    have := mul_dev h0 h1
    have h2 := h 2
    calc _ = |(w.getD 0 0 * w.getD 1 0 - c.getD 0 0 * c.getD 1 0) +
          (w.getD 2 0 - c.getD 2 0)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  | neg =>
    simp only [EOp.rad, Option.some.injEq] at hG
    subst hG
    refine ⟨?_, by simp⟩
    simp only [EOp.evalR, EOp.center, EOp.evalQ]
    push_cast
    rw [show -w.getD 0 0 - -(c.getD 0 0 : ℝ) = -(w.getD 0 0 - c.getD 0 0) by ring, abs_neg]
    exact h0
  | div =>
    simp only [EOp.rad] at hG
    split_ifs at hG with hd
    simp only [Option.some.injEq] at hG
    subst hG
    refine ⟨?_, by simp⟩
    simp only [EOp.evalR, EOp.center, EOp.evalQ, qabs_eq] at hd ⊢
    push_cast
    exact div_dev h0 h1 (by exact_mod_cast hd)
  | sqrt =>
    simp only [EOp.rad] at hG
    split_ifs at hG with hc
    simp only [Option.some.injEq] at hG
    subst hG
    obtain ⟨hz, hδ, hzc, hcz, hcρ, hz'0, hz'⟩ := hc
    have := sqrt_dev h0 hz hδ hzc hcz hcρ hz'0 hz'
    exact ⟨by simpa [EOp.evalR, EOp.center] using this.2, fun _ => this.1⟩

/-! ### A step and a run -/

/-- The store `st` of `(reference, computed error, exact error)` describes the computed values
`ys` and the exact values `xs`: the same length, and every value within its bound of its
reference (also past the end, where all are `0`). -/
def EClose (st : Array (ℚ × ℚ × ℚ)) (ys : List ℚ) (xs : List ℝ) : Prop :=
  st.size = ys.length ∧ ys.length = xs.length ∧
    ∀ i, |(ys.getD i 0 : ℝ) - ((st.getD i (0, 0, 0)).1 : ℝ)| ≤ (st.getD i (0, 0, 0)).2.1 ∧
      |xs.getD i 0 - ((st.getD i (0, 0, 0)).1 : ℝ)| ≤ (st.getD i (0, 0, 0)).2.2

/-- An entry of a mapped list, inside it. -/
lemma getD_map_lt {α : Type*} (l : List ℕ) (f : ℕ → α) (d : α) {k : ℕ} (hk : k < l.length) :
    (l.map f).getD k d = f l[k] := by
  simp [List.getD_eq_getElem?_getD, hk]

/-- An entry of a mapped list, past its end. -/
lemma getD_map_ge {α : Type*} (l : List ℕ) (f : ℕ → α) (d : α) {k : ℕ} (hk : l.length ≤ k) :
    (l.map f).getD k d = d := by
  simp [List.getD_eq_getElem?_getD, hk]

/-- The operands of a step are within their bounds of their references. -/
lemma operands_close {st : Array (ℚ × ℚ × ℚ)} {ys : List ℚ} {xs : List ℝ}
    (hc : EClose st ys xs) (args : List ℕ) (k : ℕ) :
    |((args.map fun i => ys.getD i 0).getD k 0 : ℝ) -
        ((args.map fun i => (st.getD i (0, 0, 0)).1).getD k 0 : ℝ)| ≤
      ((args.map fun i => (st.getD i (0, 0, 0)).2.1).getD k 0 : ℝ) ∧
    |(args.map fun i => xs.getD i 0).getD k 0 -
        ((args.map fun i => (st.getD i (0, 0, 0)).1).getD k 0 : ℝ)| ≤
      ((args.map fun i => (st.getD i (0, 0, 0)).2.2).getD k 0 : ℝ) := by
  by_cases hk : k < args.length
  · simp only [getD_map_lt _ _ _ hk]
    exact hc.2.2 _
  · have hk' : args.length ≤ k := by omega
    simp only [getD_map_ge _ _ _ hk']
    simp

/-- A store entry pushed after the others is read at the end. -/
lemma push_getD {α : Type*} (a : Array α) (x d : α) (i : ℕ) :
    (a.push x).getD i d = if i = a.size then x else a.getD i d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split_ifs <;> simp_all

/-- A value appended to a list is read at the end. -/
lemma append_getD {α : Type*} (l : List α) (x d : α) (i : ℕ) :
    (l ++ [x]).getD i d = if i = l.length then x else l.getD i d := by
  split_ifs with h
  · subst h; simp
  · by_cases hi : i < l.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega),
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]

/-- A list of fractions cast to the reals, entry by entry. -/
lemma castD (l : List ℚ) (k : ℕ) :
    (l.map (fun t : ℚ => (t : ℝ))).getD k 0 = (l.getD k 0 : ℝ) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[k]? <;> simp

/-- An operation other than the square root has the same exact result over the reals. -/
lemma evalQ_cast {op : EOp} (h : op ≠ .sqrt) (v : List ℚ) :
    ((op.evalQ v : ℚ) : ℝ) = op.evalR (v.map fun t : ℚ => (t : ℝ)) := by
  cases op <;> first
    | exact absurd rfl h
    | (simp only [EOp.evalQ, EOp.evalR, castD]; push_cast; ring)

/-- The exact result of an operation other than the square root depends only on the first three
operands. -/
lemma evalQ_congr (op : EOp) {v w : List ℚ} (h : ∀ k, v.getD k 0 = w.getD k 0) :
    op.evalQ v = op.evalQ w := by
  cases op <;> simp only [EOp.evalQ, h]

/-- A rounded result near the reference: within `G` before rounding, `G + u (|c| + G) + eta`
after. -/
lemma rounded_near {F : Fmt} (hu : 0 ≤ F.u) {s c G y : ℚ} (hs : |s - c| ≤ G)
    (hy : Rounds F s y) (hm : qabs c + G ≤ F.max) :
    |y - c| ≤ G + F.u * (qabs c + G) + F.eta := by
  rw [qabs_eq] at hm ⊢
  have hsc : |s| ≤ |c| + G := by
    have := abs_sub_abs_le_abs_sub s c
    linarith
  have e := hy (hsc.trans hm)
  have := mul_le_mul_of_nonneg_left hsc hu
  calc |y - c| ≤ |y - s| + |s - c| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

/-- **One step keeps the store close**: the pushed entry bounds the computed and the exact
result of the step. -/
theorem eStep_spec {F : Fmt} (hu : 0 ≤ F.u) {ex : ℚ → Bool} {st : Array (ℚ × ℚ × ℚ)}
    {ys : List ℚ} {xs : List ℝ} (hc : EClose st ys xs) {n : ENode} {q : ℚ × ℚ × ℚ}
    (hq : eStep F ex st n = some q) {y : ℚ} (hy : EStep F ex ys n y) :
    EClose (st.push q) (ys ++ [y]) (xs ++ [n.op.evalR (n.args.map fun i => xs.getD i 0)]) := by
  have hops := operands_close hc n.args
  obtain ⟨hs1, hs2, hall⟩ := hc
  unfold eStep at hq
  dsimp only at hq
  generalize n.args.map (fun i => (st.getD i (0, 0, 0)).1) = cs at hq hops
  generalize n.args.map (fun i => (st.getD i (0, 0, 0)).2.1) = as at hq hops
  generalize n.args.map (fun i => (st.getD i (0, 0, 0)).2.2) = rs at hq hops
  generalize hws : n.args.map (fun i => xs.getD i 0) = ws at hops ⊢
  generalize hvs : n.args.map (fun i => ys.getD i 0) = vs at hops hy
  rcases hGa : n.op.rad cs as with _ | G <;> rcases hGr : n.op.rad cs rs with _ | R <;>
    simp only [hGa, hGr, reduceCtorEq] at hq
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hq
  have specA := n.op.rad_spec (w := vs.map fun t : ℚ => (t : ℝ))
    (fun k => by rw [castD]; exact (hops k).1) hGa
  have specR := n.op.rad_spec (w := ws) (fun k => (hops k).2) hGr
  set c := n.op.center cs with hcdef
  -- the computed value is within `a` of `c`
  have hA : |y - c| ≤ a := by
    unfold EStep at hy
    simp only [hvs] at hy
    split_ifs at ha with h1 h2 h3
    · -- negation: exact
      simp only [Option.some.injEq] at ha
      subst ha
      rw [h1] at hy specA
      dsimp only at hy
      have := specA.1
      simp only [EOp.evalR, castD] at this
      rw [hy]
      exact_mod_cast this
    · -- exact operands, exact result
      simp only [Option.some.injEq] at ha
      subst ha
      obtain ⟨hns, has, hex⟩ := h2
      have hz : ∀ k, vs.getD k 0 = cs.getD k 0 := by
        intro k
        have h0 : as.getD k 0 = 0 := by
          by_cases hk : k < as.length
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
              Option.getD_some]
            have := List.all_eq_true.1 has _ (List.getElem_mem hk)
            simpa using this
          · simp [List.getD_eq_getElem?_getD, show as.length ≤ k by omega]
        have := (hops k).1
        rw [h0, Rat.cast_zero] at this
        exact_mod_cast sub_eq_zero.1 (abs_nonpos_iff.1 this)
      have hsc : n.op.evalQ vs = c := by
        rw [evalQ_congr _ hz, hcdef]
        cases hop : n.op <;> simp_all [EOp.center]
      have hy' : RoundsE F ex (n.op.evalQ vs) y := by
        cases hop : n.op <;> simp_all
      rw [hy'.2 (by rw [hsc]; exact hex), hsc]
      simp
    · -- rounded
      simp only [Option.some.injEq] at ha
      subst ha
      by_cases hsq : n.op = .sqrt
      · rw [hsq] at hy specA
        dsimp only at hy
        have hG := specA.1
        simp only [EOp.evalR, castD] at hG
        -- `√v ≤ |c| + G ≤ max`
        have hv : Real.sqrt (vs.getD 0 0) ≤ (qabs c + G : ℚ) := by
          rw [qabs_eq]; push_cast
          have := abs_sub_abs_le_abs_sub (Real.sqrt (vs.getD 0 0)) (c : ℝ)
          have := le_abs_self (Real.sqrt (vs.getD 0 0))
          linarith
        have e := hy (hv.trans (show ((qabs c + G : ℚ) : ℝ) ≤ F.max by exact_mod_cast h3))
        have hu' : (0 : ℝ) ≤ F.u := by exact_mod_cast hu
        have := mul_le_mul_of_nonneg_left hv hu'
        have key : |(y : ℝ) - c| ≤ ((G + F.u * (qabs c + G) + F.eta : ℚ) : ℝ) := by
          push_cast at this ⊢
          calc |(y : ℝ) - c| ≤ |(y : ℝ) - Real.sqrt (vs.getD 0 0)| +
                |Real.sqrt (vs.getD 0 0) - c| := abs_sub_le _ _ _
            _ ≤ _ := by linarith
        exact_mod_cast key
      · have hG := specA.1
        rw [← evalQ_cast hsq] at hG
        have hG' : |n.op.evalQ vs - c| ≤ G := by exact_mod_cast hG
        have hy' : RoundsE F ex (n.op.evalQ vs) y := by
          cases hop : n.op <;> simp_all
        exact rounded_near hu hG' hy'.1 h3
  have hR : |n.op.evalR ws - (c : ℝ)| ≤ R := specR.1
  -- the pushed entry
  have hlen1 : st.size = ys.length := hs1
  refine ⟨by simp [hs1], by simp [hs2], fun i => ?_⟩
  rw [push_getD, append_getD, append_getD]
  by_cases hi : i = st.size
  · have hy_i : i = ys.length := hi.trans hs1
    have hx_i : i = xs.length := hy_i.trans hs2
    rw [ite_eq_left_of_eq_true _ _ (eq_true hi), ite_eq_left_of_eq_true _ _ (eq_true hy_i),
      ite_eq_left_of_eq_true _ _ (eq_true hx_i)]
    have hRu : (R : ℝ) ≤ (upQ R : ℚ) := by exact_mod_cast le_upQ R
    split_ifs with h0
    · subst h0
      refine ⟨by exact_mod_cast hA, ?_⟩
      exact hR.trans hRu
    · have hd : (0 : ℚ) ≤ upQ c - c := sub_nonneg.2 (le_upQ c)
      have h1 : |y - upQ c| ≤ upQ (a + (upQ c - c)) := by
        calc |y - upQ c| ≤ |y - c| + |c - upQ c| := abs_sub_le _ _ _
          _ ≤ a + (upQ c - c) := by
            rw [abs_sub_comm c, abs_of_nonneg hd]; linarith
          _ ≤ _ := le_upQ _
      have h2 : |n.op.evalR ws - ((upQ c : ℚ) : ℝ)| ≤ ((upQ (R + (upQ c - c)) : ℚ) : ℝ) := by
        have hdR : (0 : ℝ) ≤ ((upQ c - c : ℚ) : ℝ) := by exact_mod_cast hd
        have hu2 : ((R + (upQ c - c) : ℚ) : ℝ) ≤ ((upQ (R + (upQ c - c)) : ℚ) : ℝ) := by
          exact_mod_cast le_upQ _
        calc |n.op.evalR ws - ((upQ c : ℚ) : ℝ)| ≤
              |n.op.evalR ws - (c : ℝ)| + |(c : ℝ) - ((upQ c : ℚ) : ℝ)| := abs_sub_le _ _ _
          _ ≤ R + ((upQ c - c : ℚ) : ℝ) := by
            rw [abs_sub_comm (c : ℝ), ← Rat.cast_sub, abs_of_nonneg hdR]; linarith
          _ ≤ _ := by push_cast at hu2 ⊢; linarith
      exact ⟨by exact_mod_cast h1, h2⟩
  · have hy_i : i ≠ ys.length := hs1 ▸ hi
    have hx_i : i ≠ xs.length := hs2 ▸ hy_i
    rw [ite_eq_right_of_eq_false _ _ (eq_false hi), ite_eq_right_of_eq_false _ _ (eq_false hy_i),
      ite_eq_right_of_eq_false _ _ (eq_false hx_i)]
    exact hall i

/-- **A run keeps the store close**: after every step of the formula, every computed and exact
value is within its bounds of its reference. -/
theorem eRun_spec {F : Fmt} (hu : 0 ≤ F.u) {ex : ℚ → Bool} :
    ∀ {prog : List ENode} {st st' : Array (ℚ × ℚ × ℚ)} {ys zs : List ℚ} {xs : List ℝ},
      EClose st ys xs → eRun F ex st prog = some st' → ERun F ex ys prog zs →
        EClose st' zs (eExact xs prog)
  | [], _, _, _, _, _, hc, hr, hrun => by
    cases hrun
    simp only [eRun, Option.some.injEq] at hr
    subst hr
    exact hc
  | n :: rest, st, st', ys, zs, xs, hc, hr, hrun => by
    cases hrun with
    | cons hy hrest =>
      simp only [eRun] at hr
      obtain ⟨q, hq, hr⟩ := Option.bind_eq_some_iff.1 hr
      simp only [eExact]
      exact eRun_spec (prog := rest) hu (eStep_spec hu hc hq hy) hr hrest

/-- The length of the exact values: the inputs and one per step. -/
lemma eExact_length : ∀ (xs : List ℝ) (prog : List ENode),
    (eExact xs prog).length = xs.length + prog.length
  | xs, [] => by simp [eExact]
  | xs, n :: rest => by
    rw [eExact, eExact_length]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- **The error of a formula** (`exprErrUp`): every run of the formula in floating point on the
inputs `xs` (each operation rounded with the model `F`, exact results kept, `RoundsE`) gives a
final result (its last value) within the checker's bound of the exact result of the formula,
over the reals. -/
theorem exprErrUp_spec {F : Fmt} {ex : ℚ → Bool} {xs : List ℚ} {prog : List ENode} {E : ℚ}
    (he : exprErrUp F ex xs prog = some E) {zs : List ℚ}
    (hrun : ERun F ex xs prog zs) :
    |(zs.getLast? |>.getD 0 : ℝ) -
        ((eExact (xs.map fun x : ℚ => (x : ℝ)) prog).getLast? |>.getD 0)| ≤ E := by
  unfold exprErrUp at he
  split_ifs at he with hcond
  obtain ⟨hu, -, hne⟩ := hcond
  obtain ⟨st, hst, rfl⟩ := Option.map_eq_some_iff.1 he
  have h0 : EClose (xs.map fun x => (x, (0 : ℚ), (0 : ℚ))).toArray xs
      (xs.map fun x : ℚ => (x : ℝ)) := by
    refine ⟨by simp, by simp, fun i => ?_⟩
    simp only [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
      List.getElem?_map]
    cases xs[i]? <;> simp
  have hc := eRun_spec hu h0 hst hrun
  obtain ⟨hs1, hs2, hall⟩ := hc
  set m := st.size - 1
  have hlast : ∀ {α : Type} (l : List α) (d : α), l ≠ [] →
      l.getLast?.getD d = l.getD (l.length - 1) d :=
    fun l d hl => by
      rw [List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]
  have hzs : zs ≠ [] := by
    intro h
    have : (eExact (xs.map fun x : ℚ => (x : ℝ)) prog).length = 0 := by
      rw [← hs2, ← hs1]; simp [h] at hs1 ⊢; omega
    rw [eExact_length] at this
    exact hne (List.length_eq_zero_iff.1 (by omega))
  have hx : eExact (xs.map fun x : ℚ => (x : ℝ)) prog ≠ [] := by
    intro h; rw [h] at hs2; exact hzs (List.length_eq_zero_iff.1 (by omega))
  rw [hlast _ _ hzs, hlast _ _ hx, ← hs2, ← hs1]
  have := hall m
  have hb := abs_sub_le ((zs.getD m 0 : ℚ) : ℝ) ((st.getD m (0, 0, 0)).1 : ℝ)
    ((eExact (xs.map fun x : ℚ => (x : ℝ)) prog).getD m 0)
  rw [abs_sub_comm ((st.getD m (0, 0, 0)).1 : ℝ)] at hb
  have hup : (((st.getD m (0, 0, 0)).2.1 + (st.getD m (0, 0, 0)).2.2 : ℚ) : ℝ) ≤
      ((upQ ((st.getD m (0, 0, 0)).2.1 + (st.getD m (0, 0, 0)).2.2) : ℚ) : ℝ) := by
    exact_mod_cast le_upQ _
  push_cast at hup
  linarith [this.1, this.2]

end Float

end Englib
