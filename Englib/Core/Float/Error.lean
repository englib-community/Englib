/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Float
public import Englib.Core.Float.Error.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Rounding errors of common algorithms: sums, dot products, Horner's rule

What a program computes in floating point is not the exact result: each operation rounds. This
file bounds, once and for all, how far the computed result of a few common algorithms can be from
the exact one, whatever the inputs, on the usual model of rounding.

**The model.** A format `F` (`Fmt`) has a unit roundoff `u`, an absolute error `eta` and a
largest finite number `max`. An operation whose exact result is `x`, with `|x| ≤ max`, gives a
number `y` with `|y − x| ≤ u |x| + eta` (`Rounds`). For the binary formats of IEEE 754 rounding
to nearest, this is proved, not assumed (`rounds_roundRaw`, from `Englib.Core.Float`). Above
`max` nothing is assumed: each bound requires that no exact intermediate result goes there.

**The algorithms**, as relations: `y` may be the result of the algorithm run in `F`.

* `TSum`: a sum in any order and grouping (a binary tree over any permutation of the terms).
* `RSum`: a sum of rounded terms, such as a dot product `Σ wᵢ xᵢ` (each product rounded, or
  exact as in a fused multiply-add).
* `Horner`: a polynomial `a₀ + x (a₁ + x (a₂ + …))` by Horner's rule, each step a rounded
  product then a rounded sum, or one fused multiply-add.

## Main definitions

* `Float.Rounds`, `Float.TSum`, `Float.RSum`, `Float.Horner`.
* `Float.hornerEval`, `Float.hornerAbs`, `Float.hornerEta`: the exact value, its bound with
  absolute values, and the part of the error bound due to `eta`.

## Main statements

* `Float.TSum.err`: **the error of a sum of `k` terms, in any order**, at most
  `((1 + u)^(k−1) − 1) Σ |t| + (k − 1)(1 + u)^(k−1) eta`.
* `Float.RSum.err`: **the error of a dot product**, or of any sum of rounded terms.
* `Float.solve_row`: **the residual of one step of a triangular solve** (forward or back
  substitution), whatever the order of its sum: the backward error of the computed unknown.
* `Float.Horner.err`: **the error of Horner's rule** for a polynomial of degree `n`, at most
  `((1 + u)^(2n) − 1) Σ |aᵢ| |x|ⁱ + hornerEta`, with or without fused multiply-add.
* `Float.pow_le_inv`: `(1 + u)^n ≤ 1 / (1 − n u)`, to bound the factors by fractions.
* `Float.rounds_roundRaw`: the model holds for rounding to nearest in the binary formats;
  `Float.rounds_roundDirRaw`: for every rounding direction, with the model `Fmt.withDir`;
  `Float.rounds_flush`: with subnormal results flushed to zero, `Fmt.flush`;
  `Float.rounds_twice`, `Float.Rounds.twice_left`: rounded in an intermediate format, then
  stored or not, `Fmt.twice`; `Float.rounds_binary_mono`: a wider format meets the model of a
  narrower one.

## Implementation notes

The bounds are the classical ones of the first-order analysis (`γ_n = n u / (1 − n u)`), kept
exact with `(1 + u)^n`, plus the terms of `eta` that cover results among the subnormal numbers.
The other rounding directions, flushing subnormal numbers to zero and an intermediate format
(double rounding) are covered by other models (`Fmt.withDir`, `Fmt.flush`, `Fmt.twice`). Not
modelled: compilers that reorder operations other than a sum (a reordered sum is covered).
Whether the program does what the model says is evidence, not proved.

## Tags

floating point, rounding error, IEEE 754, summation, dot product, Horner's rule, error analysis

## Summary

- Contents: the rounding model of a format, sums in any order, dot products, Horner's rule
- Results: **proved error bounds of the computed sums, dot products and polynomial values**
-/

@[expose] public section

namespace Englib

namespace Float

/-- Rounding in format `F`: `y` may be the result of an operation whose exact result is `x`. -/
def Rounds (F : Fmt) (x y : ℚ) : Prop := |x| ≤ F.max → |y - x| ≤ F.u * |x| + F.eta

/-- `r` may be the floating-point sum of the terms `l`, added in any order and grouping, each
addition rounded. -/
inductive TSum (F : Fmt) : List ℚ → ℚ → Prop
  /-- One term is its own sum. -/
  | leaf (a : ℚ) : TSum F [a] a
  /-- The rounded sum of two sums. -/
  | node {l₁ l₂ : List ℚ} {r₁ r₂ r : ℚ} :
      TSum F l₁ r₁ → TSum F l₂ r₂ → Rounds F (r₁ + r₂) r → TSum F (l₁ ++ l₂) r
  /-- The terms in any order. -/
  | perm {l l' : List ℚ} {r : ℚ} : TSum F l r → l.Perm l' → TSum F l' r

/-- The absolute value of a sum is at most the sum of the absolute values. -/
lemma abs_sum_le : ∀ l : List ℚ, |l.sum| ≤ (l.map abs).sum
  | [] => by simp
  | a :: l => by
    have h1 := abs_add_le a l.sum
    have h2 := abs_sum_le l
    simp only [List.sum_cons, List.map_cons]
    linarith

/-- A floating-point sum has at least one term. -/
lemma TSum.length_pos {F : Fmt} {l : List ℚ} {r : ℚ} (h : TSum F l r) : 0 < l.length := by
  induction h with
  | leaf => simp
  | node _ _ _ ih₁ _ => simp; omega
  | perm _ hp ih => rw [← hp.length_eq]; exact ih

/-- **The error of a floating-point sum in any order**: with `k` terms of absolute values summing
to `a`, if `(1 + u)^(k−1) (a + (k − 1) eta) ≤ max` (no partial sum overflows), then the sum is
within `((1 + u)^(k−1) − 1) a + (k − 1)(1 + u)^(k−1) eta` of the exact one. -/
theorem TSum.err {F : Fmt} (hu : 0 ≤ F.u) (he : 0 ≤ F.eta) {l : List ℚ} {r : ℚ}
    (h : TSum F l r) :
    (1 + F.u) ^ (l.length - 1) * ((l.map abs).sum + (l.length - 1 : ℕ) * F.eta) ≤ F.max →
    |r - l.sum| ≤ ((1 + F.u) ^ (l.length - 1) - 1) * (l.map abs).sum +
      (l.length - 1 : ℕ) * (1 + F.u) ^ (l.length - 1) * F.eta := by
  induction h with
  | leaf a => intro _; simp
  | @node l₁ l₂ r₁ r₂ r h₁ h₂ hr ih₁ ih₂ =>
    intro hmax
    have p₁ := h₁.length_pos
    have p₂ := h₂.length_pos
    set q : ℚ := 1 + F.u
    have hq : 1 ≤ q := by linarith
    set m₁ := l₁.length - 1
    set m₂ := l₂.length - 1
    have hlen : (l₁ ++ l₂).length - 1 = m₁ + m₂ + 1 := by simp [m₁, m₂]; omega
    set a₁ := (l₁.map abs).sum
    set a₂ := (l₂.map abs).sum
    have ha₁ : 0 ≤ a₁ := List.sum_nonneg (by simp)
    have ha₂ : 0 ≤ a₂ := List.sum_nonneg (by simp)
    have hsum : ((l₁ ++ l₂).map abs).sum = a₁ + a₂ := by simp [a₁, a₂]
    rw [hlen, hsum] at hmax ⊢
    rw [List.sum_append]
    set Q := q ^ (m₁ + m₂)
    have hP : q ^ (m₁ + m₂ + 1) = q * Q := by rw [pow_succ]; ring
    rw [hP] at hmax ⊢
    have hQ1 : 1 ≤ Q := one_le_pow₀ hq
    have hP₁ : q ^ m₁ ≤ Q := pow_le_pow_right₀ hq (by omega)
    have hP₂ : q ^ m₂ ≤ Q := pow_le_pow_right₀ hq (by omega)
    have h1P₁ : 1 ≤ q ^ m₁ := one_le_pow₀ hq
    have h1P₂ : 1 ≤ q ^ m₂ := one_le_pow₀ hq
    push_cast at hmax ⊢
    have hm₁ : (0 : ℚ) ≤ m₁ := Nat.cast_nonneg _
    have hm₂ : (0 : ℚ) ≤ m₂ := Nat.cast_nonneg _
    -- The bound for the whole sum, at least that of each part.
    have hB : Q * (a₁ + a₂ + (m₁ + m₂) * F.eta) ≤ q * Q * (a₁ + a₂ + (m₁ + m₂ + 1) * F.eta) := by
      have h0 : 0 ≤ Q * (a₁ + a₂ + (m₁ + m₂) * F.eta) := by positivity
      have h1 := mul_le_mul_of_nonneg_right hq h0
      have h2 : 0 ≤ q * Q * F.eta := by positivity
      have e : q * Q * (a₁ + a₂ + (m₁ + m₂ + 1) * F.eta) =
          q * (Q * (a₁ + a₂ + (m₁ + m₂) * F.eta)) + q * Q * F.eta := by ring
      rw [e]; linarith
    have g₁ : q ^ m₁ * (a₁ + m₁ * F.eta) ≤ Q * (a₁ + a₂ + (m₁ + m₂) * F.eta) :=
      mul_le_mul hP₁ (by nlinarith) (by positivity) (by positivity)
    have g₂ : q ^ m₂ * (a₂ + m₂ * F.eta) ≤ Q * (a₁ + a₂ + (m₁ + m₂) * F.eta) :=
      mul_le_mul hP₂ (by nlinarith) (by positivity) (by positivity)
    have e₁ := ih₁ (by linarith)
    have e₂ := ih₂ (by linarith)
    have s₁ : |l₁.sum| ≤ a₁ := by
      exact abs_sum_le l₁
    have s₂ : |l₂.sum| ≤ a₂ := by
      exact abs_sum_le l₂
    -- Each part is at most `q^m (a + m eta)`.
    have b₁ : |r₁| ≤ q ^ m₁ * (a₁ + m₁ * F.eta) := by
      have := abs_sub_abs_le_abs_sub r₁ l₁.sum
      nlinarith
    have b₂ : |r₂| ≤ q ^ m₂ * (a₂ + m₂ * F.eta) := by
      have := abs_sub_abs_le_abs_sub r₂ l₂.sum
      nlinarith
    have b₁₂ : |r₁ + r₂| ≤ Q * (a₁ + a₂ + (m₁ + m₂) * F.eta) := by
      have := abs_add_le r₁ r₂
      have c₁ : q ^ m₁ * (a₁ + m₁ * F.eta) ≤ Q * (a₁ + m₁ * F.eta) :=
        mul_le_mul_of_nonneg_right hP₁ (by positivity)
      have c₂ : q ^ m₂ * (a₂ + m₂ * F.eta) ≤ Q * (a₂ + m₂ * F.eta) :=
        mul_le_mul_of_nonneg_right hP₂ (by positivity)
      nlinarith
    have hround := hr (by linarith)
    have tri : |r - (l₁.sum + l₂.sum)| ≤
        |r - (r₁ + r₂)| + |r₁ - l₁.sum| + |r₂ - l₂.sum| := by
      have := abs_add_le (r - (r₁ + r₂)) (r₁ - l₁.sum)
      have := abs_add_le (r - (r₁ + r₂) + (r₁ - l₁.sum)) (r₂ - l₂.sum)
      have e : r - (l₁.sum + l₂.sum) = r - (r₁ + r₂) + (r₁ - l₁.sum) + (r₂ - l₂.sum) := by ring
      rw [e]; linarith
    have k₁ : (q ^ m₁ - 1) * a₁ + m₁ * q ^ m₁ * F.eta ≤ (Q - 1) * a₁ + m₁ * Q * F.eta := by
      have := mul_le_mul_of_nonneg_right hP₁ ha₁
      have := mul_le_mul_of_nonneg_right hP₁ (mul_nonneg hm₁ he)
      nlinarith
    have k₂ : (q ^ m₂ - 1) * a₂ + m₂ * q ^ m₂ * F.eta ≤ (Q - 1) * a₂ + m₂ * Q * F.eta := by
      have := mul_le_mul_of_nonneg_right hP₂ ha₂
      have := mul_le_mul_of_nonneg_right hP₂ (mul_nonneg hm₂ he)
      nlinarith
    have uB := mul_le_mul_of_nonneg_left b₁₂ hu
    have hqu : q = 1 + F.u := rfl
    have hη : F.eta ≤ q * Q * F.eta := by
      have h1 : 1 ≤ q * Q := one_le_mul_of_one_le_of_one_le hq hQ1
      have h2 := mul_le_mul_of_nonneg_right h1 he
      linarith
    clear_value Q q
    subst hqu
    linarith [tri, hround, uB, e₁, e₂, k₁, k₂, hη]
  | @perm l l' r h hp ih =>
    intro hmax
    have hs : l'.sum = l.sum := hp.sum_eq.symm
    have ha : (l'.map abs).sum = (l.map abs).sum := (hp.map abs).sum_eq.symm
    rw [← hp.length_eq, ha] at hmax ⊢
    rw [hs]
    exact ih hmax

/-- Rounded products: the error of their sum, the sum of their absolute values, and their
number. -/
lemma rounded {F : Fmt} : ∀ {ts ps : List ℚ}, List.Forall₂ (Rounds F) ts ps →
    (∀ t ∈ ts, |t| ≤ F.max) →
    |ps.sum - ts.sum| ≤ F.u * (ts.map abs).sum + ts.length * F.eta ∧
    (ps.map abs).sum ≤ (1 + F.u) * (ts.map abs).sum + ts.length * F.eta ∧
    ps.length = ts.length
  | [], [], .nil, _ => by simp
  | t :: ts, p :: ps, .cons hr h, hm => by
    obtain ⟨i1, i2, i3⟩ := rounded h (fun s hs => hm s (by simp [hs]))
    have e := hr (hm t (by simp))
    have hp : |p| ≤ |t| + (F.u * |t| + F.eta) := by
      have := abs_sub_abs_le_abs_sub p t; linarith
    have tri : |p + ps.sum - (t + ts.sum)| ≤ |p - t| + |ps.sum - ts.sum| := by
      have := abs_add_le (p - t) (ps.sum - ts.sum)
      have q : p + ps.sum - (t + ts.sum) = p - t + (ps.sum - ts.sum) := by ring
      rw [q]; exact this
    simp only [List.sum_cons, List.map_cons, List.length_cons]
    push_cast
    refine ⟨by nlinarith, by nlinarith, by simp [i3]⟩

/-- `(1 + u)^n ≤ 1 / (1 − n u)` when `n u < 1`. -/
lemma pow_le_inv {u : ℚ} (hu : 0 ≤ u) {n : ℕ} (h : n * u < 1) :
    (1 + u) ^ n ≤ 1 / (1 - n * u) := by
  have key : ∀ m : ℕ, (1 + u) ^ m * (1 - m * u) ≤ 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hp : 0 ≤ (1 + u) ^ m := by positivity
      have e : (1 + u) ^ (m + 1) * (1 - (↑(m + 1) : ℚ) * u) =
          (1 + u) ^ m * (1 - m * u) - (1 + u) ^ m * ((m + 1) * u ^ 2) := by push_cast; ring
      rw [e]
      have : 0 ≤ (1 + u) ^ m * ((m + 1) * u ^ 2) := by positivity
      linarith
  rw [le_div_iff₀ (by linarith)]
  exact key n


/-- `qabs` is the absolute value. -/
lemma qabs_eq (q : ℚ) : qabs q = |q| := by
  unfold qabs; split_ifs with h
  · exact (abs_of_neg h).symm
  · exact (abs_of_nonneg (not_lt.1 h)).symm

/-- `upQ` rounds up. -/
lemma le_upQ (x : ℚ) : x ≤ upQ x := by
  unfold upQ
  have hs : (0 : ℚ) < 2 ^ (64 + x.den.log2 - x.num.natAbs.log2) := by positivity
  rw [le_div_iff₀ hs]
  exact Int.le_ceil _

/-- `downQ` rounds down. -/
lemma downQ_le (x : ℚ) : downQ x ≤ x := by
  have := le_upQ (-x); unfold downQ; linarith

/-- `y` may be the floating-point sum of the terms `ts`, each term rounded first (for a dot
product, `ts` are the exact products `wᵢ xᵢ`): the rounded terms `ps`, then any sum of them. -/
def RSum (F : Fmt) (ts : List ℚ) (y : ℚ) : Prop :=
  ∃ ps : List ℚ, List.Forall₂ (Rounds F) ts ps ∧ TSum F ps y

/-- **The error of a sum of rounded terms, such as a dot product.** With `n` terms of absolute
values summing to `A`, `P = (1 + u)^(n−1)` and `A' = (1 + u) A + n eta` (a bound on the sum of
the absolute values of the rounded terms): if no term and no partial sum overflows, the sum is
within `(P − 1) A' + (n − 1) P eta + u A + n eta` of the exact `Σ t`. -/
theorem RSum.err {F : Fmt} (hu : 0 ≤ F.u) (he : 0 ≤ F.eta) {ts : List ℚ} {y : ℚ}
    (h : RSum F ts y) (ht : ∀ t ∈ ts, |t| ≤ F.max)
    (hmax : (1 + F.u) ^ (ts.length - 1) *
      ((1 + F.u) * (ts.map abs).sum + ts.length * F.eta + (ts.length - 1 : ℕ) * F.eta) ≤ F.max) :
    |y - ts.sum| ≤ ((1 + F.u) ^ (ts.length - 1) - 1) *
        ((1 + F.u) * (ts.map abs).sum + ts.length * F.eta) +
      (ts.length - 1 : ℕ) * (1 + F.u) ^ (ts.length - 1) * F.eta +
      F.u * (ts.map abs).sum + ts.length * F.eta := by
  obtain ⟨ps, hr, hs⟩ := h
  obtain ⟨i1, i2, i3⟩ := rounded hr ht
  set P := (1 + F.u) ^ (ts.length - 1)
  have hP : 1 ≤ P := one_le_pow₀ (by linarith)
  have hm : (0 : ℚ) ≤ (ts.length - 1 : ℕ) * F.eta := by positivity
  have e := hs.err hu he (by
    rw [i3]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hmax)
  rw [i3] at e
  have k : (P - 1) * (ps.map abs).sum ≤
      (P - 1) * ((1 + F.u) * (ts.map abs).sum + ts.length * F.eta) :=
    mul_le_mul_of_nonneg_left i2 (by linarith)
  have tri : |y - ts.sum| ≤ |y - ps.sum| + |ps.sum - ts.sum| := by
    have := abs_add_le (y - ps.sum) (ps.sum - ts.sum)
    rwa [show y - ps.sum + (ps.sum - ts.sum) = y - ts.sum by ring] at this
  linarith

/-- The bound of `RSum.err` for `n` terms of absolute values summing to `A`:
`(P − 1)((1 + u) A + n eta) + (n − 1) P eta + u A + n eta`, `P = (1 + u)^(n−1)`. -/
def rsumErr (F : Fmt) (n : ℕ) (A : ℚ) : ℚ :=
  ((1 + F.u) ^ (n - 1) - 1) * ((1 + F.u) * A + n * F.eta) +
    (n - 1 : ℕ) * (1 + F.u) ^ (n - 1) * F.eta + F.u * A + n * F.eta

lemma rsumErr_nonneg {F : Fmt} (hu : 0 ≤ F.u) (he : 0 ≤ F.eta) (n : ℕ) {A : ℚ} (hA : 0 ≤ A) :
    0 ≤ rsumErr F n A := by
  unfold rsumErr
  have : 1 ≤ (1 + F.u) ^ (n - 1) := one_le_pow₀ (by linarith)
  have : 0 ≤ ((1 + F.u) ^ (n - 1) - 1) * ((1 + F.u) * A + n * F.eta) :=
    mul_nonneg (by linarith) (by positivity)
  have : 0 ≤ ((n - 1 : ℕ) : ℚ) * (1 + F.u) ^ (n - 1) * F.eta := by positivity
  have : 0 ≤ F.u * A := mul_nonneg hu hA
  have : 0 ≤ (n : ℚ) * F.eta := by positivity
  linarith

/-- **One step of a triangular solve** (forward or back substitution): `x = fl(s / d)`, where
`s` is the floating-point value of `b + Σ tⱼ` and the terms `tⱼ = −lⱼ xⱼ` are the products with
the unknowns already computed, each rounded, summed in any order. The residual of the row,
`|b + Σ tⱼ − d x|`, is at most `E + u (A + E) + eta |d|`, with `A = |b| + Σ |tⱼ|` and `E` the
bound of the sum (`rsumErr`): the computed `x` solves the row exactly up to that much. The
conditions: no term, no partial sum and no quotient overflows. -/
theorem solve_row {F : Fmt} (hu : 0 ≤ F.u) (he : 0 ≤ F.eta) {b d s x : ℚ} {ts : List ℚ}
    (hs : RSum F (b :: ts) s) (hx : Rounds F (s / d) x) (hd : d ≠ 0)
    (ht : ∀ t ∈ b :: ts, |t| ≤ F.max)
    (hmax : (1 + F.u) ^ ts.length *
      ((1 + F.u) * ((b :: ts).map abs).sum + (ts.length + 1 : ℕ) * F.eta +
        ts.length * F.eta) ≤ F.max)
    (hq : (((b :: ts).map abs).sum + rsumErr F (ts.length + 1) ((b :: ts).map abs).sum) / |d| ≤
      F.max) :
    |b + ts.sum - d * x| ≤ rsumErr F (ts.length + 1) ((b :: ts).map abs).sum +
      F.u * (((b :: ts).map abs).sum + rsumErr F (ts.length + 1) ((b :: ts).map abs).sum) +
      F.eta * |d| := by
  set A := ((b :: ts).map abs).sum
  set E := rsumErr F (ts.length + 1) A
  have e := hs.err hu he ht (by simpa [A] using hmax)
  have e' : |s - (b + ts.sum)| ≤ E := by
    simpa [E, rsumErr, A] using e
  have hA : |b + ts.sum| ≤ A := by simpa [A] using abs_sum_le (b :: ts)
  have hsA : |s| ≤ A + E := by
    have := abs_sub_abs_le_abs_sub s (b + ts.sum); linarith
  have hd0 : 0 < |d| := abs_pos.mpr hd
  have hsd : |s / d| ≤ F.max := by
    rw [abs_div]; exact le_trans (div_le_div_of_nonneg_right hsA hd0.le) hq
  have r := hx hsd
  -- `|s − d x| = |d| |s / d − x| ≤ u |s| + eta |d|`
  have r' : |s - d * x| ≤ F.u * |s| + F.eta * |d| := by
    have e1 : s - d * x = -(d * (x - s / d)) := by field_simp; ring
    rw [e1, abs_neg, abs_mul]
    have := mul_le_mul_of_nonneg_left r hd0.le
    rw [abs_div, mul_add, ← mul_assoc, mul_comm |d| F.u, mul_assoc, mul_div_cancel₀ _ hd0.ne']
      at this
    linarith
  have tri : |b + ts.sum - d * x| ≤ |s - (b + ts.sum)| + |s - d * x| := by
    have := abs_add_le (-(s - (b + ts.sum))) (s - d * x)
    rw [abs_neg, show -(s - (b + ts.sum)) + (s - d * x) = b + ts.sum - d * x by ring] at this
    exact this
  have := mul_le_mul_of_nonneg_left hsA hu
  linarith

/-- The exact value of `a₀ + x (a₁ + x (a₂ + …))`, the coefficients `aᵢ` listed from `a₀`. -/
def hornerEval (x : ℚ) : List ℚ → ℚ
  | [] => 0
  | a :: as => a + x * hornerEval x as

/-- `Σ |aᵢ| |x|ⁱ`: the bound on the value with absolute values, which the error bound scales. -/
def hornerAbs (x : ℚ) (as : List ℚ) : ℚ := hornerEval |x| (as.map abs)

/-- The part of the error bound of Horner's rule after `m` steps due to `eta`:
`e₀ = 0`, `e_{m+1} = (1 + u)² |x| e_m + (2 + u) eta`. -/
def hornerEta (F : Fmt) (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | m + 1 => (1 + F.u) ^ 2 * |x| * hornerEta F x m + (2 + F.u) * F.eta

/-- `y` may be the value at `x` of the polynomial of coefficients `as` (from `a₀`), computed by
Horner's rule in `F`: each step rounds the product `r x` then the sum with the next coefficient,
or computes `r x + a` with one rounding (a fused multiply-add). -/
inductive Horner (F : Fmt) (x : ℚ) : List ℚ → ℚ → Prop
  /-- The leading coefficient is the start. -/
  | last (a : ℚ) : Horner F x [a] a
  /-- A step: the product rounded, then the sum rounded. -/
  | step {a : ℚ} {as : List ℚ} {r m y : ℚ} :
      Horner F x as r → Rounds F (r * x) m → Rounds F (m + a) y → Horner F x (a :: as) y
  /-- A step with a fused multiply-add: `r x + a` rounded once. -/
  | fma {a : ℚ} {as : List ℚ} {r y : ℚ} :
      Horner F x as r → Rounds F (r * x + a) y → Horner F x (a :: as) y

/-- The bound on `|y|` and on the exact intermediate results of Horner's rule on `as`:
`(1 + u)^(2n) Σ |aᵢ| |x|ⁱ + hornerEta n`, `n` the degree. -/
def hornerBound (F : Fmt) (x : ℚ) (as : List ℚ) : ℚ :=
  (1 + F.u) ^ (2 * (as.length - 1)) * hornerAbs x as + hornerEta F x (as.length - 1)

/-- No exact intermediate result of Horner's rule overflows: the bound of every step is at most
`max`. -/
def HornerFits (F : Fmt) (x : ℚ) : List ℚ → Prop
  | [] => True
  | a :: as => hornerBound F x (a :: as) ≤ F.max ∧ HornerFits F x as

lemma hornerAbs_cons (x a : ℚ) (as : List ℚ) :
    hornerAbs x (a :: as) = |a| + |x| * hornerAbs x as := rfl

lemma hornerAbs_nonneg (x : ℚ) : ∀ as : List ℚ, 0 ≤ hornerAbs x as
  | [] => le_refl _
  | a :: as => by
    rw [hornerAbs_cons]; have := hornerAbs_nonneg x as; positivity

lemma abs_hornerEval_le (x : ℚ) : ∀ as : List ℚ, |hornerEval x as| ≤ hornerAbs x as
  | [] => by simp [hornerEval, hornerAbs]
  | a :: as => by
    rw [hornerAbs_cons, hornerEval]
    have h := abs_hornerEval_le x as
    calc |a + x * hornerEval x as| ≤ |a| + |x| * |hornerEval x as| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ _ := by have := abs_nonneg x; nlinarith

lemma hornerEta_nonneg {F : Fmt} (hu : 0 ≤ F.u) (he : 0 ≤ F.eta) (x : ℚ) :
    ∀ m, 0 ≤ hornerEta F x m
  | 0 => le_refl _
  | m + 1 => by
    have := hornerEta_nonneg hu he x m
    simp only [hornerEta]; positivity

lemma Horner.length_pos {F : Fmt} {x : ℚ} {as : List ℚ} {y : ℚ} (h : Horner F x as y) :
    0 < as.length := by
  cases h <;> simp

/-- **The error of Horner's rule.** For a polynomial of degree `n` (coefficients `as`, from
`a₀`), if no intermediate result overflows (`HornerFits`), the computed value is within
`((1 + u)^(2n) − 1) Σ |aᵢ| |x|ⁱ + hornerEta n` of the exact one, with or without fused
multiply-add at each step. -/
theorem Horner.err {F : Fmt} (hu : 0 ≤ F.u) (he : 0 ≤ F.eta) {x : ℚ} {as : List ℚ} {y : ℚ}
    (h : Horner F x as y) (hf : HornerFits F x as) :
    |y - hornerEval x as| ≤ ((1 + F.u) ^ (2 * (as.length - 1)) - 1) * hornerAbs x as +
      hornerEta F x (as.length - 1) := by
  induction h with
  | last a => simp [hornerEval, hornerEta]
  | @step a as r m y hr h1 h2 ih =>
    obtain ⟨hb, hf'⟩ := hf
    have hl := hr.length_pos
    have ih := ih hf'
    set j := as.length - 1
    have hj : (a :: as).length - 1 = j + 1 := by simp [j]; omega
    unfold hornerBound at hb
    rw [hj] at hb ⊢
    have hθ : 1 ≤ 1 + F.u := by linarith
    set T := (1 + F.u) ^ (2 * j)
    have hT : 1 ≤ T := one_le_pow₀ hθ
    have hT' : (1 + F.u) ^ (2 * (j + 1)) = (1 + F.u) ^ 2 * T := by rw [mul_add, pow_add]; ring
    set Q' := hornerAbs x as
    set e' := hornerEta F x j
    have hQ' : 0 ≤ Q' := hornerAbs_nonneg x as
    have he' : 0 ≤ e' := hornerEta_nonneg hu he x j
    have hQ : hornerAbs x (a :: as) = |a| + |x| * Q' := rfl
    have hE : hornerEta F x (j + 1) = (1 + F.u) ^ 2 * |x| * e' + (2 + F.u) * F.eta := rfl
    rw [hT', hQ, hE] at hb ⊢
    set P' := hornerEval x as
    have hP' : |P'| ≤ Q' := abs_hornerEval_le x as
    have hPe : hornerEval x (a :: as) = a + x * P' := rfl
    rw [hPe]
    have hx := abs_nonneg x
    have ha := abs_nonneg a
    have hQx0 : 0 ≤ Q' * |x| := mul_nonneg hQ' hx
    have hT0 : 0 ≤ T := by linarith
    clear_value T Q' e' P'
    set Q := |a| + |x| * Q'
    have hQx : Q' * |x| ≤ Q := by simp only [Q]; linarith [mul_comm Q' |x|]
    have hQ0 : 0 ≤ Q := by linarith
    have hQe : Q = |a| + |x| * Q' := rfl
    clear_value Q
    -- the product `r x`
    have d1 : |r * x - P' * x| ≤ (T - 1) * (Q' * |x|) + e' * |x| := by
      rw [← sub_mul, abs_mul]
      have := mul_le_mul_of_nonneg_right ih hx
      linarith
    have px : |P' * x| ≤ Q' * |x| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hP' hx
    have b1 : |r * x| ≤ T * (Q' * |x|) + e' * |x| := by
      have := abs_add_le (P' * x) (r * x - P' * x)
      rw [show P' * x + (r * x - P' * x) = r * x by ring] at this
      linarith
    have u0 : 0 ≤ F.u * (1 + F.u) := mul_nonneg hu (by linarith)
    have g1 : T * (Q' * |x|) ≤ (1 + F.u) ^ 2 * T * Q := by
      have h1 := mul_le_mul_of_nonneg_left hQx (by linarith : (0 : ℚ) ≤ T)
      have h2 : 0 ≤ (F.u * (2 + F.u)) * (T * Q) :=
        mul_nonneg (by positivity) (mul_nonneg hT0 hQ0)
      linarith
    have g2 : e' * |x| ≤ (1 + F.u) ^ 2 * |x| * e' := by
      have : 0 ≤ (F.u * (2 + F.u)) * (|x| * e') :=
        mul_nonneg (by positivity) (mul_nonneg hx he')
      linarith
    have g5 : F.eta ≤ (2 + F.u) * F.eta := by linarith [mul_nonneg (by linarith : 0 ≤ 1 + F.u) he]
    have hm := h1 (by linarith)
    have ub1 := mul_le_mul_of_nonneg_left b1 hu
    -- `D`: the error after the product
    set Dv := ((1 + F.u) * T - 1) * (Q' * |x|) + (1 + F.u) * (e' * |x|) + F.eta
    have D : |m - P' * x| ≤ Dv := by
      have := abs_add_le (m - r * x) (r * x - P' * x)
      rw [show m - r * x + (r * x - P' * x) = m - P' * x by ring] at this
      simp only [Dv]
      linarith
    have pa : |a + x * P'| ≤ Q := by
      have := abs_add_le a (x * P'); rw [abs_mul] at this
      have := mul_le_mul_of_nonneg_left hP' hx
      rw [hQe]; linarith [mul_comm Q' |x|]
    have b2 : |m + a| ≤ Q + Dv := by
      have := abs_add_le (a + x * P') (m - P' * x)
      rw [show a + x * P' + (m - P' * x) = m + a by ring] at this
      linarith
    have c0 : 0 ≤ (1 + F.u) * T - 1 := by linarith [mul_nonneg hu hT0]
    have g3 : ((1 + F.u) * T - 1) * (Q' * |x|) ≤ ((1 + F.u) * T - 1) * Q :=
      mul_le_mul_of_nonneg_left hQx c0
    have g6 : Q + ((1 + F.u) * T - 1) * Q ≤ (1 + F.u) ^ 2 * T * Q := by
      have : 0 ≤ (F.u * (1 + F.u)) * (T * Q) := mul_nonneg u0 (mul_nonneg hT0 hQ0)
      linarith
    have g7 : (1 + F.u) * (e' * |x|) ≤ (1 + F.u) ^ 2 * |x| * e' := by
      have : 0 ≤ (F.u * (1 + F.u)) * (|x| * e') := mul_nonneg u0 (mul_nonneg hx he')
      linarith
    have hy := h2 (by simp only [Dv] at b2; linarith)
    have ub2 := mul_le_mul_of_nonneg_left b2 hu
    have tri : |y - (a + x * P')| ≤ |y - (m + a)| + |m - P' * x| := by
      have := abs_add_le (y - (m + a)) (m - P' * x)
      rwa [show y - (m + a) + (m - P' * x) = y - (a + x * P') by ring] at this
    -- the total: `u Q + (1 + u) D + eta`
    have c1 : 0 ≤ (1 + F.u) ^ 2 * T - 1 - F.u := by
      have := mul_nonneg (by positivity : (0 : ℚ) ≤ 2 * F.u + F.u ^ 2) (by linarith : 0 ≤ T - 1)
      nlinarith
    have g8 : ((1 + F.u) ^ 2 * T - 1 - F.u) * (Q' * |x|) ≤ ((1 + F.u) ^ 2 * T - 1 - F.u) * Q :=
      mul_le_mul_of_nonneg_left hQx c1
    have g9 : (1 + F.u) * (1 + F.u) * (e' * |x|) ≤ (1 + F.u) ^ 2 * |x| * e' := le_of_eq (by ring)
    have g10 : (1 + F.u) * F.eta + F.eta ≤ (2 + F.u) * F.eta := le_of_eq (by ring)
    have fin : |y - (a + x * P')| ≤ F.u * Q + (1 + F.u) * Dv + F.eta := by
      simp only [Dv] at ub2 D ⊢; linarith
    simp only [Dv] at fin
    linarith
  | @fma a as r y hr h1 ih =>
    obtain ⟨hb, hf'⟩ := hf
    have hl := hr.length_pos
    have ih := ih hf'
    set j := as.length - 1
    have hj : (a :: as).length - 1 = j + 1 := by simp [j]; omega
    unfold hornerBound at hb
    rw [hj] at hb ⊢
    have hθ : 1 ≤ 1 + F.u := by linarith
    set T := (1 + F.u) ^ (2 * j)
    have hT : 1 ≤ T := one_le_pow₀ hθ
    have hT' : (1 + F.u) ^ (2 * (j + 1)) = (1 + F.u) ^ 2 * T := by rw [mul_add, pow_add]; ring
    set Q' := hornerAbs x as
    set e' := hornerEta F x j
    have hQ' : 0 ≤ Q' := hornerAbs_nonneg x as
    have he' : 0 ≤ e' := hornerEta_nonneg hu he x j
    have hQ : hornerAbs x (a :: as) = |a| + |x| * Q' := rfl
    have hE : hornerEta F x (j + 1) = (1 + F.u) ^ 2 * |x| * e' + (2 + F.u) * F.eta := rfl
    rw [hT', hQ, hE] at hb ⊢
    set P' := hornerEval x as
    have hP' : |P'| ≤ Q' := abs_hornerEval_le x as
    have hPe : hornerEval x (a :: as) = a + x * P' := rfl
    rw [hPe]
    have hx := abs_nonneg x
    have ha := abs_nonneg a
    have hT0 : 0 ≤ T := by linarith
    clear_value T Q' e' P'
    set Q := |a| + |x| * Q'
    have hQx : Q' * |x| ≤ Q := by simp only [Q]; linarith [mul_comm Q' |x|]
    have hQ0 : 0 ≤ Q := by linarith [mul_nonneg hQ' hx]
    have hQe : Q = |a| + |x| * Q' := rfl
    clear_value Q
    have d1 : |r * x - P' * x| ≤ (T - 1) * (Q' * |x|) + e' * |x| := by
      rw [← sub_mul, abs_mul]
      have := mul_le_mul_of_nonneg_right ih hx
      linarith
    have pa : |a + x * P'| ≤ Q := by
      have := abs_add_le a (x * P'); rw [abs_mul] at this
      have := mul_le_mul_of_nonneg_left hP' hx
      rw [hQe]; linarith [mul_comm Q' |x|]
    have b2 : |r * x + a| ≤ Q + |r * x - P' * x| := by
      have := abs_add_le (a + x * P') (r * x - P' * x)
      rw [show a + x * P' + (r * x - P' * x) = r * x + a by ring] at this
      linarith
    have c0 : 0 ≤ T - 1 := by linarith
    have g1 : (T - 1) * (Q' * |x|) ≤ (T - 1) * Q := mul_le_mul_of_nonneg_left hQx c0
    have u0 : 0 ≤ F.u * (2 + F.u) := mul_nonneg hu (by linarith)
    have g4 : T * Q ≤ (1 + F.u) ^ 2 * T * Q := by
      have : 0 ≤ (F.u * (2 + F.u)) * (T * Q) := mul_nonneg u0 (mul_nonneg hT0 hQ0)
      linarith
    have g2 : e' * |x| ≤ (1 + F.u) ^ 2 * |x| * e' := by
      have : 0 ≤ (F.u * (2 + F.u)) * (|x| * e') := mul_nonneg u0 (mul_nonneg hx he')
      linarith
    have g5 : 0 ≤ (2 + F.u) * F.eta := mul_nonneg (by linarith) he
    have hy := h1 (by linarith)
    have tri : |y - (a + x * P')| ≤ |y - (r * x + a)| + |r * x - P' * x| := by
      have := abs_add_le (y - (r * x + a)) (r * x - P' * x)
      rwa [show y - (r * x + a) + (r * x - P' * x) = y - (a + x * P') by ring] at this
    have ub := mul_le_mul_of_nonneg_left b2 hu
    have ud := mul_le_mul_of_nonneg_left d1 hu
    -- `u Q + (1 + u) |r x − P' x| + eta`
    have g6 : F.u * Q + (1 + F.u) * ((T - 1) * Q) ≤ ((1 + F.u) ^ 2 * T - 1) * Q := by
      have : 0 ≤ (F.u * (1 + F.u)) * (T * Q) := mul_nonneg (mul_nonneg hu (by linarith))
        (mul_nonneg hT0 hQ0)
      linarith
    have g7 : (1 + F.u) * (e' * |x|) ≤ (1 + F.u) ^ 2 * |x| * e' := by
      have : 0 ≤ (F.u * (1 + F.u)) * (|x| * e') := mul_nonneg (mul_nonneg hu (by linarith))
        (mul_nonneg hx he')
      linarith
    have g8 : (1 + F.u) * ((T - 1) * (Q' * |x|)) ≤ (1 + F.u) * ((T - 1) * Q) :=
      mul_le_mul_of_nonneg_left g1 (by linarith)
    have g9 : F.eta ≤ (2 + F.u) * F.eta := by
      linarith [mul_nonneg (by linarith : (0 : ℚ) ≤ 1 + F.u) he]
    linarith


/-! ### The bounds the checker computes -/

lemma le_foldl_upQ : ∀ (ts : List ℚ) (s : ℚ),
    s + (ts.map abs).sum ≤ ts.foldl (fun s t => upQ (s + qabs t)) s
  | [], s => by simp
  | t :: ts, s => by
    have h := le_foldl_upQ ts (upQ (s + qabs t))
    have h2 := le_upQ (s + qabs t)
    rw [qabs_eq] at h2
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [qabs_eq] at h ⊢
    linarith

/-- `absSumUp` is at least `Σ |t|`. -/
lemma abs_sum_le_absSumUp (ts : List ℚ) : (ts.map abs).sum ≤ absSumUp ts := by
  have := le_foldl_upQ ts 0; unfold absSumUp; linarith

/-- `powUp` is at least `(1 + u)^k`. -/
lemma pow_le_powUp {F : Fmt} (hu : 0 ≤ F.u) {k : ℕ} (h : (k : ℚ) * F.u < 1) :
    (1 + F.u) ^ k ≤ powUp F k :=
  (pow_le_inv hu h).trans (le_upQ _)

/-- **The checker's bound on a sum**: if `sumErrUp F ts = some E`, every floating-point sum of
the terms `ts`, in any order and grouping, is within `E` of the exact sum. -/
theorem sumErrUp_spec {F : Fmt} {ts : List ℚ} {E : ℚ} (h : sumErrUp F ts = some E) {y : ℚ}
    (hy : TSum F ts y) : |y - ts.sum| ≤ E := by
  unfold sumErrUp at h
  dsimp only at h
  split_ifs at h with hc
  obtain ⟨_, hu, he, hn, hfit⟩ := hc
  cases h
  set A := absSumUp ts
  set P := powUp F (ts.length - 1)
  have hA := abs_sum_le_absSumUp ts
  have hA0 : 0 ≤ (ts.map abs).sum := List.sum_nonneg (by simp)
  have hT := pow_le_powUp hu hn
  have hT1 : 1 ≤ (1 + F.u) ^ (ts.length - 1) := one_le_pow₀ (by linarith)
  have hm : (0 : ℚ) ≤ (ts.length - 1 : ℕ) := Nat.cast_nonneg _
  have hfit' : (1 + F.u) ^ (ts.length - 1) * ((ts.map abs).sum + (ts.length - 1 : ℕ) * F.eta)
      ≤ F.max :=
    le_trans (mul_le_mul hT (by linarith) (by positivity) (by linarith)) hfit
  have e := hy.err hu he hfit'
  have k1 : ((1 + F.u) ^ (ts.length - 1) - 1) * (ts.map abs).sum ≤ (P - 1) * A :=
    mul_le_mul (by linarith) hA hA0 (by linarith)
  have k2 : ((ts.length - 1 : ℕ) : ℚ) * (1 + F.u) ^ (ts.length - 1) * F.eta ≤
      (ts.length - 1 : ℕ) * P * F.eta := by
    have := mul_le_mul_of_nonneg_left hT hm
    exact mul_le_mul_of_nonneg_right this he
  linarith

/-- **The checker's bound on a dot product**: if `dotErrUp F a b = some E`, every
floating-point dot product of `a` and `b` (each product rounded or exact, the sum in any order
and grouping) is within `E` of the exact `Σ aᵢ bᵢ`. -/
theorem dotErrUp_spec {F : Fmt} {a b : List ℚ} {E : ℚ} (h : dotErrUp F a b = some E) {y : ℚ}
    (hy : RSum F (List.zipWith (· * ·) a b) y) :
    |y - (List.zipWith (· * ·) a b).sum| ≤ E := by
  unfold dotErrUp at h
  dsimp only at h
  split_ifs at h with hc
  obtain ⟨_, _, hu, he, hn, hall, hfit⟩ := hc
  cases h
  set ts := List.zipWith (· * ·) a b
  set A := absSumUp ts
  set P := powUp F (ts.length - 1)
  have ht : ∀ t ∈ ts, |t| ≤ F.max := by
    intro t htm
    have := List.all_eq_true.mp hall t htm
    simpa [qabs_eq] using this
  have hA := abs_sum_le_absSumUp ts
  have hA0 : 0 ≤ (ts.map abs).sum := List.sum_nonneg (by simp)
  have hT := pow_le_powUp hu hn
  have hT1 : 1 ≤ (1 + F.u) ^ (ts.length - 1) := one_le_pow₀ (by linarith)
  have hm : (0 : ℚ) ≤ (ts.length - 1 : ℕ) := Nat.cast_nonneg _
  have hu1 : 0 ≤ 1 + F.u := by linarith
  have hA' : (1 + F.u) * (ts.map abs).sum ≤ (1 + F.u) * A := mul_le_mul_of_nonneg_left hA hu1
  have hfit' : (1 + F.u) ^ (ts.length - 1) * ((1 + F.u) * (ts.map abs).sum +
      ts.length * F.eta + (ts.length - 1 : ℕ) * F.eta) ≤ F.max :=
    le_trans (mul_le_mul hT (by linarith) (by positivity) (by linarith)) hfit
  have e := RSum.err hu he hy ht hfit'
  have k1 : ((1 + F.u) ^ (ts.length - 1) - 1) * ((1 + F.u) * (ts.map abs).sum +
      ts.length * F.eta) ≤ (P - 1) * ((1 + F.u) * A + ts.length * F.eta) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  have k2 : ((ts.length - 1 : ℕ) : ℚ) * (1 + F.u) ^ (ts.length - 1) * F.eta ≤
      (ts.length - 1 : ℕ) * P * F.eta := by
    have := mul_le_mul_of_nonneg_left hT hm
    exact mul_le_mul_of_nonneg_right this he
  have k3 : F.u * (ts.map abs).sum ≤ F.u * A := mul_le_mul_of_nonneg_left hA hu
  linarith

/-- What `hornerScan` proves of a suffix: its bounds are at least `Σ |aᵢ| |x|ⁱ` and the part
of the error due to `eta`, and no intermediate result overflows. -/
theorem hornerScan_spec {F : Fmt} (hu : 0 ≤ F.u) (he : 0 ≤ F.eta) (x : ℚ) :
    ∀ {as : List ℚ} {Q e : ℚ}, hornerScan F x as = some (Q, e) →
      hornerAbs x as ≤ Q ∧ hornerEta F x (as.length - 1) ≤ e ∧ HornerFits F x as
  | [], _, _, h => by simp [hornerScan] at h
  | [a], Q, e, h => by
    unfold hornerScan at h
    split_ifs at h with hc
    cases h
    rw [qabs_eq] at hc ⊢
    refine ⟨by simp [hornerAbs, hornerEval], by simp [hornerEta], ?_, trivial⟩
    simp [hornerBound, hornerAbs, hornerEval, hornerEta, hc]
  | a :: b :: bs, Q, e, h => by
    unfold hornerScan at h
    obtain ⟨⟨Q', e'⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hQ', he', hfit⟩ := hornerScan_spec hu he x hp
    simp only at h
    split_ifs at h with hc
    cases h
    obtain ⟨hn, hb⟩ := hc
    have hx := abs_nonneg x
    have hT := pow_le_powUp hu hn
    have habs : hornerAbs x (a :: b :: bs) ≤ upQ (qabs a + qabs x * Q') := by
      rw [hornerAbs_cons, qabs_eq, qabs_eq]
      have := mul_le_mul_of_nonneg_left hQ' hx
      linarith [le_upQ (|a| + |x| * Q')]
    have heta : hornerEta F x ((a :: b :: bs).length - 1) ≤
        upQ ((1 + F.u) ^ 2 * qabs x * e' + (2 + F.u) * F.eta) := by
      have hl : (a :: b :: bs).length - 1 = (b :: bs).length - 1 + 1 := by simp
      rw [hl, hornerEta, qabs_eq]
      have := mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ (1 + F.u) ^ 2 * |x|)
      linarith [le_upQ ((1 + F.u) ^ 2 * |x| * e' + (2 + F.u) * F.eta)]
    refine ⟨habs, heta, ?_, hfit⟩
    unfold hornerBound
    have hl : 2 * ((a :: b :: bs).length - 1) = 2 * (bs.length + 1) := by simp
    rw [hl]
    have hQ0 := hornerAbs_nonneg x (a :: b :: bs)
    have hP0 : 0 ≤ powUp F (2 * (bs.length + 1)) :=
      le_trans (by positivity) (pow_le_powUp hu (by exact_mod_cast hn))
    have := mul_le_mul (pow_le_powUp hu (by exact_mod_cast hn)) habs hQ0 hP0
    linarith

/-- **The checker's bound on Horner's rule**: if `hornerErrUp F x as = some E`, every
evaluation of the polynomial of coefficients `as` at `x` by Horner's rule in `F`, with or
without fused multiply-add, is within `E` of the exact value. -/
theorem hornerErrUp_spec {F : Fmt} {x : ℚ} {as : List ℚ} {E : ℚ}
    (h : hornerErrUp F x as = some E) {y : ℚ} (hy : Horner F x as y) :
    |y - hornerEval x as| ≤ E := by
  unfold hornerErrUp at h
  split_ifs at h with hc
  obtain ⟨hu, he⟩ := hc
  obtain ⟨⟨Q, e⟩, hs, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  obtain ⟨hQ, he', hfit⟩ := hornerScan_spec hu he x hs
  have err := hy.err hu he hfit
  have hl := hy.length_pos
  have hT1 : 1 ≤ (1 + F.u) ^ (2 * (as.length - 1)) := one_le_pow₀ (by linarith)
  have hT : (1 + F.u) ^ (2 * (as.length - 1)) ≤ powUp F (2 * (as.length - 1)) := by
    rcases Nat.lt_or_ge as.length 2 with h1 | h1
    · have : as.length - 1 = 0 := by omega
      rw [this, mul_zero, pow_zero]
      have := le_upQ (1 / (1 - ((0 : ℕ) : ℚ) * F.u))
      simp only [Nat.cast_zero, zero_mul, sub_zero, div_one] at this
      unfold powUp; simpa using this
    · -- the scan checked `2 j u < 1` at the top, `j = as.length − 1`
      obtain ⟨a, b, bs, rfl⟩ : ∃ a b bs, as = a :: b :: bs := by
        match as, h1 with
        | a :: b :: bs, _ => exact ⟨a, b, bs, rfl⟩
      unfold hornerScan at hs
      obtain ⟨p, _, hs⟩ := Option.bind_eq_some_iff.mp hs
      simp only at hs
      split_ifs at hs with hc
      have hl2 : 2 * ((a :: b :: bs).length - 1) = 2 * (bs.length + 1) := by simp
      rw [hl2]
      exact pow_le_powUp hu (by exact_mod_cast hc.1)
  have hQ0 := hornerAbs_nonneg x as
  have := mul_le_mul (by linarith : (1 + F.u) ^ (2 * (as.length - 1)) - 1 ≤
    powUp F (2 * (as.length - 1)) - 1) hQ (hQ0) (by linarith)
  simp only
  linarith


/-! ### Triangular solves -/

/-- `xs` (newest first) may be the unknowns computed by a triangular solve in `F`, the rows
(newest first) given as the coefficients of the unknowns already computed (newest first), the
diagonal `d` and the right-hand side `b`: each unknown is `fl(s / d)`, with `s` the
floating-point value of `b − Σ lⱼ xⱼ` (products rounded or fused, the sum in any order). -/
inductive TriSolve (F : Fmt) : List (List ℚ × ℚ × ℚ) → List ℚ → Prop
  /-- No row, no unknown. -/
  | nil : TriSolve F [] []
  /-- One more row. -/
  | cons {row : List ℚ} {d b s x : ℚ} {rows : List (List ℚ × ℚ × ℚ)} {xs : List ℚ} :
      TriSolve F rows xs → row.length = xs.length →
      RSum F (b :: List.zipWith (fun l y => -(l * y)) row xs) s → Rounds F (s / d) x →
      TriSolve F ((row, d, b) :: rows) (x :: xs)

/-- The exact solution of the same rows (newest first). -/
def triExact : List (List ℚ × ℚ × ℚ) → List ℚ
  | [] => []
  | (row, d, b) :: rows =>
    ((b - (List.zipWith (· * ·) row (triExact rows)).sum) / d) :: triExact rows

/-- The bounds `(X, e)` hold for the computed `xs` against the exact `ys`. -/
def TriBounds : List ℚ → List ℚ → List (ℚ × ℚ) → Prop
  | x :: xs, y :: ys, p :: ps => |x| ≤ p.1 ∧ |x - y| ≤ p.2 ∧ TriBounds xs ys ps
  | [], [], [] => True
  | _, _, _ => False

/-- Sums over a row, from the bounds of the unknowns: the absolute values of the terms, each
term, and the difference of the sums with the computed and the exact unknowns. -/
lemma row_sums : ∀ {row xs ys : List ℚ} {ps : List (ℚ × ℚ)}, TriBounds xs ys ps →
    row.length = xs.length →
    ((List.zipWith (fun l y => -(l * y)) row xs).map abs).sum ≤
      ((List.zipWith (· * ·) row (ps.map Prod.fst)).map abs).sum ∧
    (∀ t ∈ List.zipWith (fun l y => -(l * y)) row xs, ∃ t' ∈
      List.zipWith (· * ·) row (ps.map Prod.fst), |t| ≤ |t'|) ∧
    |(List.zipWith (· * ·) row xs).sum - (List.zipWith (· * ·) row ys).sum| ≤
      ((List.zipWith (· * ·) row (ps.map Prod.snd)).map abs).sum
  | [], xs, ys, ps, _, _ => by simp
  | l :: row, x :: xs, y :: ys, p :: ps, h, hl => by
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨i1, i2, i3⟩ := row_sums (row := row) h3 (by simpa using hl)
    have hX : |l * x| ≤ |l * p.1| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ((abs_nonneg x).trans h1)]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg l)
    have hE : |l * x - l * y| ≤ |l * p.2| := by
      rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg ((abs_nonneg _).trans h2)]
      exact mul_le_mul_of_nonneg_left h2 (abs_nonneg l)
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, List.map, abs_neg]
      linarith
    · intro t ht
      simp only [List.zipWith_cons_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact ⟨l * p.1, by simp, by rw [abs_neg]; exact hX⟩
      · obtain ⟨t', ht', h⟩ := i2 t ht
        exact ⟨t', by simp [ht'], h⟩
    · simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, List.map]
      have := abs_add_le (l * x - l * y) ((List.zipWith (· * ·) row xs).sum -
        (List.zipWith (· * ·) row ys).sum)
      rw [show l * x - l * y + ((List.zipWith (· * ·) row xs).sum -
        (List.zipWith (· * ·) row ys).sum) = l * x + (List.zipWith (· * ·) row xs).sum -
        (l * y + (List.zipWith (· * ·) row ys).sum) by ring] at this
      linarith
  | _ :: _, [], _, _, _, hl => by simp at hl
  | _ :: _, _ :: _, [], _, h, _ => by simp [TriBounds] at h

lemma zipWith_neg_sum (row xs : List ℚ) :
    (List.zipWith (fun l y => -(l * y)) row xs).sum = -(List.zipWith (· * ·) row xs).sum := by
  induction row generalizing xs with
  | nil => simp
  | cons l row ih =>
    cases xs with
    | nil => simp
    | cons x xs => simp only [List.zipWith_cons_cons, List.sum_cons, ih]; ring

/-- **One row of the checker's triangular solve**: from the bounds of the unknowns already
computed, `triStep` gives bounds on the new one. -/
theorem triStep_spec {F : Fmt} (hu : 0 ≤ F.u) (he : 0 ≤ F.eta) {row : List ℚ} {d b s x : ℚ}
    {xs ys : List ℚ} {ps : List (ℚ × ℚ)} {q : ℚ × ℚ} (hb : TriBounds xs ys ps)
    (hl : row.length = xs.length)
    (hs : RSum F (b :: List.zipWith (fun l y => -(l * y)) row xs) s)
    (hx : Rounds F (s / d) x) (h : triStep F row d b ps = some q) :
    |x| ≤ q.1 ∧ |x - (b - (List.zipWith (· * ·) row ys).sum) / d| ≤ q.2 := by
  unfold triStep at h
  dsimp only at h
  split_ifs at h with hc
  obtain ⟨hlp, hd, hn, hbm, hall, hfit, hq⟩ := hc
  cases h
  obtain ⟨i1, i2, i3⟩ := row_sums hb hl
  set ts := List.zipWith (fun l y => -(l * y)) row xs
  have hts : ts.length = row.length := by simp [ts, hl]
  set n := row.length
  set Xs := ps.map Prod.fst
  set es := ps.map Prod.snd
  set A := upQ (qabs b + absSumUp (List.zipWith (· * ·) row Xs))
  set P := powUp F n
  set E := (P - 1) * ((1 + F.u) * A + ((n + 1 : ℕ) : ℚ) * F.eta) +
    (n : ℚ) * P * F.eta + F.u * A + ((n + 1 : ℕ) : ℚ) * F.eta
  -- the sum of the absolute values of the terms, and its bound `A`
  set A' := ((b :: ts).map abs).sum
  have hA' : A' ≤ A := by
    have k1 := abs_sum_le_absSumUp (List.zipWith (· * ·) row Xs)
    have k2 : |b| + absSumUp (List.zipWith (· * ·) row Xs) ≤ A := by
      rw [← qabs_eq]; exact le_upQ _
    simp only [A', List.map_cons, List.sum_cons]
    linarith
  have hA0 : 0 ≤ A' := List.sum_nonneg (by simp)
  have hT := pow_le_powUp hu hn
  have hT1 : 1 ≤ (1 + F.u) ^ n := one_le_pow₀ (by linarith)
  have hn0 : (0 : ℚ) ≤ n := Nat.cast_nonneg _
  -- the conditions of `solve_row`
  have ht : ∀ t ∈ b :: ts, |t| ≤ F.max := by
    intro t htm
    rcases List.mem_cons.mp htm with rfl | htm
    · rw [← qabs_eq]; exact hbm
    · obtain ⟨t', ht', hle⟩ := i2 t htm
      have := List.all_eq_true.mp hall t' ht'
      simp only [decide_eq_true_eq] at this
      rw [qabs_eq] at this; linarith
  have hmax : (1 + F.u) ^ ts.length * ((1 + F.u) * A' + (ts.length + 1 : ℕ) * F.eta +
      ts.length * F.eta) ≤ F.max := by
    rw [hts]
    refine le_trans (mul_le_mul hT ?_ (by positivity) (by linarith)) hfit
    have := mul_le_mul_of_nonneg_left hA' (by linarith : (0 : ℚ) ≤ 1 + F.u)
    linarith
  have hE : rsumErr F (ts.length + 1) A' ≤ E := by
    rw [hts]
    unfold rsumErr
    simp only [Nat.add_sub_cancel]
    have k1 : ((1 + F.u) ^ n - 1) * ((1 + F.u) * A' + ((n + 1 : ℕ) : ℚ) * F.eta) ≤
        (P - 1) * ((1 + F.u) * A + ((n + 1 : ℕ) : ℚ) * F.eta) := by
      have := mul_le_mul_of_nonneg_left hA' (by linarith : (0 : ℚ) ≤ 1 + F.u)
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    have k2 : (n : ℚ) * (1 + F.u) ^ n * F.eta ≤ (n : ℚ) * P * F.eta :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT hn0) he
    have k3 := mul_le_mul_of_nonneg_left hA' hu
    simp only [E]
    linarith
  have hE0 : 0 ≤ rsumErr F (ts.length + 1) A' := rsumErr_nonneg hu he _ hA0
  have hd0 : 0 < |d| := abs_pos.mpr hd
  have hq' : (A' + rsumErr F (ts.length + 1) A') / |d| ≤ F.max := by
    refine le_trans (div_le_div_of_nonneg_right
      (show A' + rsumErr F (ts.length + 1) A' ≤ A + E by linarith) hd0.le) ?_
    rw [← qabs_eq]; exact hq
  have res := solve_row hu he hs hx hd ht hmax hq'
  -- the residual `R`, then the bounds of `x`
  set R := E + F.u * (A + E) + F.eta * qabs d
  have hR : |b + ts.sum - d * x| ≤ R := by
    have := mul_le_mul_of_nonneg_left (show A' + rsumErr F (ts.length + 1) A' ≤ A + E by
      linarith) hu
    simp only [R, qabs_eq]; linarith
  have hsd : |s / d| ≤ (A + E) / |d| := by
    rw [abs_div]
    have e : |s - (b + ts.sum)| ≤ rsumErr F (ts.length + 1) A' := by
      simpa [rsumErr, A'] using hs.err hu he ht (by simpa [A'] using hmax)
    have hsum : |b + ts.sum| ≤ A' := by simpa [A'] using abs_sum_le (b :: ts)
    have : |s| ≤ A' + rsumErr F (ts.length + 1) A' := by
      have := abs_sub_abs_le_abs_sub s (b + ts.sum)
      linarith
    exact div_le_div_of_nonneg_right (by linarith) hd0.le
  constructor
  · -- `|x| ≤ (1 + u) |s / d| + eta`
    have r := hx (le_trans hsd (by rw [← qabs_eq]; exact hq))
    have : |x| ≤ (1 + F.u) * |s / d| + F.eta := by
      have := abs_sub_abs_le_abs_sub x (s / d); linarith
    have k := mul_le_mul_of_nonneg_left hsd (by linarith : (0 : ℚ) ≤ 1 + F.u)
    refine le_trans ?_ (le_upQ _)
    rw [qabs_eq, mul_div_assoc]; linarith
  · -- `d (x − y) = −(b − Σ l x̂ − d x) − Σ l (x̂ − y)`
    set y := (b - (List.zipWith (· * ·) row ys).sum) / d
    have hy : d * y = b - (List.zipWith (· * ·) row ys).sum := by
      simp only [y]; field_simp
    have key : d * (x - y) = -(b + ts.sum - d * x) - ((List.zipWith (· * ·) row xs).sum -
        (List.zipWith (· * ·) row ys).sum) := by
      rw [mul_sub, hy, zipWith_neg_sum]; ring
    have hdx : |d| * |x - y| ≤ R + ((List.zipWith (· * ·) row es).map abs).sum := by
      rw [← abs_mul, key]
      have := abs_sub (-(b + ts.sum - d * x)) ((List.zipWith (· * ·) row xs).sum -
        (List.zipWith (· * ·) row ys).sum)
      rw [abs_neg] at this
      linarith
    have k := abs_sum_le_absSumUp (List.zipWith (· * ·) row es)
    refine le_trans ?_ (le_upQ _)
    rw [le_div_iff₀ (by rw [qabs_eq]; exact hd0), qabs_eq, mul_comm]
    linarith

/-- **The checker's triangular solve**: if `triScan F rows = some ps`, the unknowns `xs`
computed in `F` (any order of the sums, products rounded or fused) are within the bounds `ps`
of the exact solution, each one. -/
theorem triScan_spec {F : Fmt} (hu : 0 ≤ F.u) (he : 0 ≤ F.eta) :
    ∀ {rows : List (List ℚ × ℚ × ℚ)} {xs : List ℚ} {ps : List (ℚ × ℚ)},
      TriSolve F rows xs → triScan F rows = some ps → TriBounds xs (triExact rows) ps
  | [], [], ps, .nil, h => by
    simp only [triScan, Option.some.injEq] at h
    subst h
    trivial
  | (row, d, b) :: rows, x :: xs, ps, .cons hr hl hs hx, h => by
    unfold triScan at h
    obtain ⟨ps', hps', h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    have ih := triScan_spec hu he hr hps'
    obtain ⟨h1, h2⟩ := triStep_spec hu he ih hl hs hx hq
    exact ⟨h1, by simpa [triExact] using h2, ih⟩

lemma le_foldl_max : ∀ (ps : List (ℚ × ℚ)) (m : ℚ),
    m ≤ ps.foldl (fun m p => max m p.2) m ∧ ∀ p ∈ ps, p.2 ≤ ps.foldl (fun m p => max m p.2) m
  | [], m => by simp
  | p :: ps, m => by
    obtain ⟨h1, h2⟩ := le_foldl_max ps (max m p.2)
    refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact le_trans (le_max_right _ _) h1
    · exact h2 q hq

lemma TriBounds.err_le {xs ys : List ℚ} {ps : List (ℚ × ℚ)} (h : TriBounds xs ys ps) {E : ℚ}
    (hE : ∀ p ∈ ps, p.2 ≤ E) : ∀ z ∈ xs.zip ys, |z.1 - z.2| ≤ E := by
  induction ps generalizing xs ys with
  | nil => cases xs <;> cases ys <;> simp_all [TriBounds]
  | cons p ps ih =>
    cases xs with
    | nil => simp [TriBounds] at h
    | cons x xs =>
      cases ys with
      | nil => simp [TriBounds] at h
      | cons y ys =>
        obtain ⟨_, h2, h3⟩ := h
        intro z hz
        simp only [List.zip_cons_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact h2.trans (hE p (by simp))
        · exact ih h3 (fun q hq => hE q (by simp [hq])) z hz

/-- **The checker's bound on a triangular solve**: if `triErrUp F rows = some E`, every
unknown computed in `F` is within `E` of the exact one. -/
theorem triErrUp_spec {F : Fmt} {rows : List (List ℚ × ℚ × ℚ)} {E : ℚ}
    (h : triErrUp F rows = some E) {xs : List ℚ} (hx : TriSolve F rows xs) :
    ∀ z ∈ xs.zip (triExact rows), |z.1 - z.2| ≤ E := by
  unfold triErrUp at h
  split_ifs at h with hc
  obtain ⟨ps, hps, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (triScan_spec hc.1 hc.2 hx hps).err_le (le_foldl_max ps 0).2


/-! ### Straight-line programs: factorizations and solves -/

lemma array_getD_push {α : Type} (a : Array α) (x d : α) (i : ℕ) :
    (a.push x).getD i d = if i = a.size then x else a.getD i d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split_ifs <;> rfl

lemma list_sum_map_sub {ι : Type} (l : List ι) (f g : ι → ℚ) :
    (l.map f).sum - (l.map g).sum = (l.map fun i => f i - g i).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; linarith

lemma list_sum_map_neg {ι : Type} (l : List ι) (f : ι → ℚ) :
    (l.map fun i => -f i).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Sums of products whose factors are within errors of exact ones: the absolute values of the
terms, each term, and the difference with the exact sum. -/
lemma terms_bounds {ι : Type} (T : List ι) (lh xh l x el ex : ι → ℚ)
    (h1 : ∀ p ∈ T, |lh p - l p| ≤ el p) (h2 : ∀ p ∈ T, |xh p - x p| ≤ ex p) :
    ((T.map fun p => -(lh p * xh p)).map abs).sum ≤
        (T.map fun p => (|l p| + el p) * (|x p| + ex p)).sum ∧
      (∀ p ∈ T, |-(lh p * xh p)| ≤ (|l p| + el p) * (|x p| + ex p)) ∧
      |(T.map fun p => lh p * xh p).sum - (T.map fun p => l p * x p).sum| ≤
        (T.map fun p => (|l p| + el p) * ex p + el p * |x p|).sum := by
  have pt : ∀ p ∈ T, |-(lh p * xh p)| ≤ (|l p| + el p) * (|x p| + ex p) := by
    intro p hp
    have a1 := abs_sub_abs_le_abs_sub (lh p) (l p)
    have a2 := abs_sub_abs_le_abs_sub (xh p) (x p)
    rw [abs_neg, abs_mul]
    exact mul_le_mul (by linarith [h1 p hp]) (by linarith [h2 p hp]) (abs_nonneg _)
      (by linarith [abs_nonneg (l p), abs_nonneg (lh p), h1 p hp])
  refine ⟨?_, pt, ?_⟩
  · rw [List.map_map]
    exact List.sum_le_sum fun p hp => pt p hp
  · rw [list_sum_map_sub]
    refine (abs_sum_le _).trans ?_
    rw [List.map_map]
    refine List.sum_le_sum fun p hp => ?_
    have a1 := abs_sub_abs_le_abs_sub (lh p) (l p)
    have e1 := (abs_nonneg _).trans (h1 p hp)
    have e2 := (abs_nonneg _).trans (h2 p hp)
    simp only [Function.comp_apply]
    rw [show lh p * xh p - l p * x p = lh p * (xh p - x p) + (lh p - l p) * x p by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have k1 := mul_le_mul (show |lh p| ≤ |l p| + el p by linarith [h1 p hp]) (h2 p hp)
      (abs_nonneg _) (by linarith [abs_nonneg (l p)])
    have k2 := mul_le_mul_of_nonneg_right (h1 p hp) (abs_nonneg (x p))
    linarith

/-- **One row with a divisor known within bounds**: the residual of `x = fl(fl(b + Σ t) / d)`
and a bound on `|x|`, from a bound `A` on the absolute values of the terms and bounds
`lo ≤ |d| ≤ hi`. -/
theorem row_core {F : Fmt} (hu : 0 ≤ F.u) (he : 0 ≤ F.eta) {b d s x : ℚ} {ts : List ℚ}
    (hs : RSum F (b :: ts) s) (hx : Rounds F (s / d) x) {A lo hi : ℚ}
    (hA : ((b :: ts).map abs).sum ≤ A) (ht : ∀ t ∈ b :: ts, |t| ≤ F.max)
    (hn : (ts.length : ℚ) * F.u < 1)
    (hfit : powUp F ts.length * ((1 + F.u) * A + ((ts.length + 1 : ℕ) : ℚ) * F.eta +
      (ts.length : ℚ) * F.eta) ≤ F.max)
    (hlo : 0 < lo) (hdlo : lo ≤ |d|) (hdhi : |d| ≤ hi)
    (hq : (A + stepE F ts.length A (powUp F ts.length)) / lo ≤ F.max) :
    |b + ts.sum - d * x| ≤ stepE F ts.length A (powUp F ts.length) +
        F.u * (A + stepE F ts.length A (powUp F ts.length)) + F.eta * hi ∧
      |x| ≤ (1 + F.u) * (A + stepE F ts.length A (powUp F ts.length)) / lo + F.eta := by
  set n := ts.length
  set P := powUp F n
  set E := stepE F n A P
  set A' := ((b :: ts).map abs).sum
  have hA0 : 0 ≤ A' := List.sum_nonneg (by simp)
  have hT := pow_le_powUp hu hn
  have hT1 : 1 ≤ (1 + F.u) ^ n := one_le_pow₀ (by linarith)
  have hn0 : (0 : ℚ) ≤ n := Nat.cast_nonneg _
  have hmax : (1 + F.u) ^ n * ((1 + F.u) * A' + (n + 1 : ℕ) * F.eta + n * F.eta) ≤ F.max := by
    refine le_trans (mul_le_mul hT ?_ (by positivity) (by linarith)) hfit
    have := mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℚ) ≤ 1 + F.u)
    linarith
  have hE : rsumErr F (n + 1) A' ≤ E := by
    unfold rsumErr
    simp only [Nat.add_sub_cancel]
    have k1 : ((1 + F.u) ^ n - 1) * ((1 + F.u) * A' + ((n + 1 : ℕ) : ℚ) * F.eta) ≤
        (P - 1) * ((1 + F.u) * A + ((n + 1 : ℕ) : ℚ) * F.eta) := by
      have := mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℚ) ≤ 1 + F.u)
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    have k2 : (n : ℚ) * (1 + F.u) ^ n * F.eta ≤ (n : ℚ) * P * F.eta :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT hn0) he
    have k3 := mul_le_mul_of_nonneg_left hA hu
    simp only [E, stepE]
    linarith
  have hE0 : 0 ≤ rsumErr F (n + 1) A' := rsumErr_nonneg hu he _ hA0
  have hd0 : 0 < |d| := lt_of_lt_of_le hlo hdlo
  have hd : d ≠ 0 := abs_pos.mp hd0
  have hsd : |s / d| ≤ (A + E) / lo := by
    rw [abs_div]
    have e : |s - (b + ts.sum)| ≤ rsumErr F (n + 1) A' := by
      simpa [rsumErr, A'] using hs.err hu he ht (by simpa [A'] using hmax)
    have hsum : |b + ts.sum| ≤ A' := by simpa [A'] using abs_sum_le (b :: ts)
    have : |s| ≤ A + E := by
      have := abs_sub_abs_le_abs_sub s (b + ts.sum)
      linarith
    exact div_le_div₀ (by linarith) this hlo hdlo
  have hq' : (A' + rsumErr F (n + 1) A') / |d| ≤ F.max :=
    le_trans (div_le_div₀ (by linarith) (by linarith) hlo hdlo) hq
  have res := solve_row hu he hs hx hd ht hmax hq'
  constructor
  · have := mul_le_mul_of_nonneg_left (show A' + rsumErr F (n + 1) A' ≤ A + E by linarith) hu
    have := mul_le_mul_of_nonneg_left hdhi he
    linarith
  · have r := hx (le_trans hsd hq)
    have : |x| ≤ (1 + F.u) * |s / d| + F.eta := by
      have := abs_sub_abs_le_abs_sub x (s / d); linarith
    have k := mul_le_mul_of_nonneg_left hsd (by linarith : (0 : ℚ) ≤ 1 + F.u)
    rw [mul_div_assoc]; linarith

/-- The computed values `h` are within the errors of the store `st` (exact values and error
bounds), place by place. -/
def Close (h : Array ℚ) (st : Array (ℚ × ℚ)) : Prop :=
  h.size = st.size ∧ ∀ i, |h.getD i 0 - (st.getD i (0, 0)).1| ≤ (st.getD i (0, 0)).2

/-- `h'` may be the store after a run of the program in `F` from the store `h`: each step
pushes `fl(s / d)`, `s` the floating-point value of `b − Σ lₖ xₖ` (products rounded or fused,
the sum in any order and grouping). -/
inductive SlpRun (F : Fmt) : Array ℚ → List SlpStep → Array ℚ → Prop
  /-- No step. -/
  | nil (h : Array ℚ) : SlpRun F h [] h
  /-- One more step. -/
  | cons {h h' : Array ℚ} {s : SlpStep} {rest : List SlpStep} {v x : ℚ} :
      RSum F (h.getD s.b 0 :: s.terms.map fun p => -(h.getD p.1 0 * h.getD p.2 0)) v →
      Rounds F (v / h.getD s.d 0) x → SlpRun F (h.push x) rest h' → SlpRun F h (s :: rest) h'

/-- **One step of the checker's program**: if the computed operands are within their errors,
the computed result is within the error `slpStep` gives of its exact value. -/
theorem slpStep_spec {F : Fmt} (hu : 0 ≤ F.u) (he : 0 ≤ F.eta) {h : Array ℚ}
    {st : Array (ℚ × ℚ)} (hc : Close h st) {s : SlpStep} {v x : ℚ} {q : ℚ × ℚ}
    (hs : RSum F (h.getD s.b 0 :: s.terms.map fun p => -(h.getD p.1 0 * h.getD p.2 0)) v)
    (hx : Rounds F (v / h.getD s.d 0) x) (hq : slpStep F st s = some q) :
    |x - q.1| ≤ q.2 := by
  have cl := hc.2
  have er0 : ∀ i, 0 ≤ (st.getD i (0, 0)).2 := fun i => (abs_nonneg _).trans (cl i)
  have hle : ∀ i, |h.getD i 0| ≤ |(st.getD i (0, 0)).1| + (st.getD i (0, 0)).2 := fun i => by
    have := abs_sub_abs_le_abs_sub (h.getD i 0) (st.getD i (0, 0)).1; linarith [cl i]
  unfold slpStep at hq
  dsimp only at hq
  split_ifs at hq with hcnd
  obtain ⟨hlo, hn, hbm, hall, hfit, hqm⟩ := hcnd
  cases hq
  simp only [List.map_map, Function.comp_def, List.length_map, qabs_eq] at hlo hn hbm hall
  simp only [List.map_map, Function.comp_def, List.length_map, qabs_eq] at hfit hqm ⊢
  obtain ⟨t1, t2, t3⟩ := terms_bounds s.terms (fun p => h.getD p.1 0) (fun p => h.getD p.2 0)
    (fun p => (st.getD p.1 (0, 0)).1) (fun p => (st.getD p.2 (0, 0)).1)
    (fun p => (st.getD p.1 (0, 0)).2) (fun p => (st.getD p.2 (0, 0)).2)
    (fun p _ => cl p.1) (fun p _ => cl p.2)
  set ts := s.terms.map fun p => -(h.getD p.1 0 * h.getD p.2 0)
  have hlen : ts.length = s.terms.length := by simp [ts]
  set mags := s.terms.map fun p => (|(st.getD p.1 (0, 0)).1| + (st.getD p.1 (0, 0)).2) *
    (|(st.getD p.2 (0, 0)).1| + (st.getD p.2 (0, 0)).2)
  set errs := s.terms.map fun p => (|(st.getD p.1 (0, 0)).1| + (st.getD p.1 (0, 0)).2) *
    (st.getD p.2 (0, 0)).2 + (st.getD p.1 (0, 0)).2 * |(st.getD p.2 (0, 0)).1|
  set bV := (st.getD s.b (0, 0)).1
  set bE := (st.getD s.b (0, 0)).2
  set dV := (st.getD s.d (0, 0)).1
  set dE := (st.getD s.d (0, 0)).2
  set A := upQ (|bV| + bE + absSumUp mags)
  set E := stepE F s.terms.length A (powUp F s.terms.length)
  -- the conditions of `row_core`
  have hmagsum : mags.sum ≤ absSumUp mags :=
    (le_abs_self _).trans ((abs_sum_le mags).trans (abs_sum_le_absSumUp mags))
  have hA : ((h.getD s.b 0 :: ts).map abs).sum ≤ A := by
    have := le_upQ (|bV| + bE + absSumUp mags)
    simp only [List.map_cons, List.sum_cons]
    linarith [hle s.b]
  have ht : ∀ t ∈ h.getD s.b 0 :: ts, |t| ≤ F.max := by
    intro t htm
    rcases List.mem_cons.mp htm with rfl | htm
    · linarith [hle s.b]
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp htm
      have := List.all_eq_true.mp hall _ (List.mem_map_of_mem hp)
      simp only [decide_eq_true_eq] at this
      exact (t2 p hp).trans this
  have hdlo : |dV| - dE ≤ |h.getD s.d 0| := by
    have := abs_sub_abs_le_abs_sub (st.getD s.d (0, 0)).1 (h.getD s.d 0)
    rw [abs_sub_comm] at this
    linarith [cl s.d]
  obtain ⟨hR, hX⟩ := row_core hu he hs hx hA ht (by rwa [hlen]) (by rwa [hlen]) hlo hdlo
    (hle s.d) (by rwa [hlen])
  rw [hlen] at hR hX
  -- the error: `dV (x − z) = (dV − d̂) x − residual + (b̂ − bV) − (Σ l̂ x̂ − Σ l x)`
  set X := upQ ((1 + F.u) * (A + E) / (|dV| - dE) + F.eta)
  have hXx : |x| ≤ X := hX.trans (le_upQ _)
  have hdV : 0 < |dV| := by linarith [er0 s.d]
  have hd : dV ≠ 0 := abs_pos.mp hdV
  set SH := (s.terms.map fun p => h.getD p.1 0 * h.getD p.2 0).sum
  set SV := (s.terms.map fun p => (st.getD p.1 (0, 0)).1 * (st.getD p.2 (0, 0)).1).sum
  have hts : ts.sum = -SH := list_sum_map_neg _ _
  have key : dV * (x - (bV - SV) / dV) = (dV - h.getD s.d 0) * x -
      (h.getD s.b 0 + ts.sum - h.getD s.d 0 * x) + (h.getD s.b 0 - bV) - (SH - SV) := by
    rw [hts]; field_simp; ring
  have k1 : |(dV - h.getD s.d 0) * x| ≤ dE * X := by
    rw [abs_mul]
    have := cl s.d
    rw [abs_sub_comm] at this
    exact mul_le_mul this hXx (abs_nonneg _) (er0 s.d)
  have k2 : (errs.map id).sum ≤ absSumUp errs := by
    rw [List.map_id]
    exact (le_abs_self _).trans ((abs_sum_le errs).trans (abs_sum_le_absSumUp errs))
  rw [List.map_id] at k2
  have hb := cl s.b
  have main : |dV| * |x - (bV - SV) / dV| ≤ dE * X + (E + F.u * (A + E) + F.eta * (|dV| + dE)) +
      bE + absSumUp errs := by
    rw [← abs_mul, key]
    have a1 := abs_sub ((dV - h.getD s.d 0) * x - (h.getD s.b 0 + ts.sum - h.getD s.d 0 * x) +
      (h.getD s.b 0 - bV)) (SH - SV)
    have a2 := abs_add_le ((dV - h.getD s.d 0) * x - (h.getD s.b 0 + ts.sum - h.getD s.d 0 * x))
      (h.getD s.b 0 - bV)
    have a3 := abs_sub ((dV - h.getD s.d 0) * x) (h.getD s.b 0 + ts.sum - h.getD s.d 0 * x)
    linarith
  refine le_trans ?_ (le_upQ _)
  rw [le_div_iff₀ hdV, mul_comm]
  linarith

/-- **The checker's program**: if `slpRun F st prog = some st'` and the computed values start
within the errors of `st`, every run of the program in `F` ends within the errors of `st'`. -/
theorem slpRun_spec {F : Fmt} (hu : 0 ≤ F.u) (he : 0 ≤ F.eta) {h h' : Array ℚ}
    {prog : List SlpStep} (hr : SlpRun F h prog h') :
    ∀ {st st' : Array (ℚ × ℚ)}, Close h st → slpRun F st prog = some st' → Close h' st' := by
  induction hr with
  | nil h =>
    intro st st' hc hs
    simp only [slpRun, Option.some.injEq] at hs
    subst hs
    exact hc
  | cons hs hx _ ih =>
    intro st st' hc hrun
    simp only [slpRun] at hrun
    obtain ⟨q, hq, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    refine ih ⟨by simp [hc.1], fun i => ?_⟩ hrun
    rw [array_getD_push, array_getD_push, ← hc.1]
    split_ifs
    · exact slpStep_spec hu he hc hs hx hq
    · exact hc.2 i

lemma close_luStore (A : List (List ℚ)) (b : List ℚ) :
    Close (A.flatten ++ b ++ [1]).toArray (luStore A b) := by
  refine ⟨by simp [luStore, Function.comp_def], fun i => ?_⟩
  simp only [luStore, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map]
  cases (A.flatten ++ b ++ [1])[i]? <;> simp

lemma le_foldl_max_nat (f : ℕ → ℚ) : ∀ (l : List ℕ) (m : ℚ),
    m ≤ l.foldl (fun m i => max m (f i)) m ∧ ∀ i ∈ l, f i ≤ l.foldl (fun m i => max m (f i)) m
  | [], m => by simp
  | i :: l, m => by
    obtain ⟨h1, h2⟩ := le_foldl_max_nat f l (max m (f i))
    refine ⟨le_trans (le_max_left _ _) h1, fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact le_trans (le_max_right _ _) h1
    · exact h2 j hj

/-- **The checker's bound on a program**: if `progErrUp F st prog X = some (xs, E)` and the
computed values start within the errors of `st`, every run of the program in `F` computes the
value at each place of `X` within `E` of the exact value in `xs`. -/
theorem progErrUp_spec {F : Fmt} {st : Array (ℚ × ℚ)} {prog : List SlpStep} {X : Array ℕ}
    {xs : List ℚ} {E : ℚ} (h : progErrUp F st prog X = some (xs, E)) {h0 h' : Array ℚ}
    (hc : Close h0 st) (hr : SlpRun F h0 prog h') :
    ∀ z ∈ (X.toList.map fun i => h'.getD i 0).zip xs, |z.1 - z.2| ≤ E := by
  unfold progErrUp at h
  split_ifs at h with hc'
  obtain ⟨st', hst, hq⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at hq
  obtain ⟨rfl, rfl⟩ := hq
  have cl := (slpRun_spec hc'.1 hc'.2 hr hc hst).2
  intro z hz
  rw [List.zip_map'] at hz
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
  exact (cl i).trans ((le_foldl_max_nat _ _ 0).2 i hi)

/-- **The checker's bound on `A x = b` by LU factorization**: if `luErrUp F A b = some (xs, E)`,
every run in `F` of the factorization (Doolittle, no pivoting) and of the two substitutions,
from the inputs as given, computes each unknown within `E` of the exact value in `xs`. -/
theorem luErrUp_spec {F : Fmt} {A : List (List ℚ)} {b xs : List ℚ} {E : ℚ}
    (h : luErrUp F A b = some (xs, E)) {h' : Array ℚ}
    (hr : SlpRun F (A.flatten ++ b ++ [1]).toArray (luProgram b.length).1 h') :
    ∀ z ∈ ((luProgram b.length).2.toList.map fun i => h'.getD i 0).zip xs, |z.1 - z.2| ≤ E := by
  unfold luErrUp at h
  split_ifs at h
  exact progErrUp_spec h (close_luStore A b) hr

lemma close_ldltStore (A : List (List ℚ)) (b : List ℚ) :
    Close (A.flatten ++ b ++ [1, 0, -1]).toArray (ldltStore A b) := by
  refine ⟨by simp [ldltStore, Function.comp_def], fun i => ?_⟩
  simp only [ldltStore, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map]
  cases (A.flatten ++ b ++ [1, 0, -1])[i]? <;> simp

/-- **The checker's bound on `A x = b` by `L D Lᵀ` factorization**: if
`ldltErrUp F A b = some (xs, E)`, every run in `F` of the factorization and of the three
substitutions, from the inputs as given, computes each unknown within `E` of the exact value
in `xs`. -/
theorem ldltErrUp_spec {F : Fmt} {A : List (List ℚ)} {b xs : List ℚ} {E : ℚ}
    (h : ldltErrUp F A b = some (xs, E)) {h' : Array ℚ}
    (hr : SlpRun F (A.flatten ++ b ++ [1, 0, -1]).toArray (ldltProgram b.length).1 h') :
    ∀ z ∈ ((ldltProgram b.length).2.toList.map fun i => h'.getD i 0).zip xs,
      |z.1 - z.2| ≤ E := by
  unfold ldltErrUp at h
  split_ifs at h
  exact progErrUp_spec h (close_ldltStore A b) hr

/-- `luSolves` means that `x` solves `A x = b` exactly, row by row. -/
theorem luSolves_spec {A : List (List ℚ)} {b x : List ℚ} (h : luSolves A b x = true) :
    ∀ rb ∈ A.zip b, (List.zipWith (· * ·) rb.1 x).sum = rb.2 := by
  unfold luSolves at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  intro rb hrb
  exact (h.2 rb hrb).2


/-! ### Recurrences: error accumulated over the steps of a loop -/

/-- A dot product with `Σ |terms| ≤ S`: its error is at most `dotDelta`. -/
lemma dot_core {F : Fmt} (hu : 0 ≤ F.u) (he : 0 ≤ F.eta) {ts : List ℚ} {y S : ℚ}
    (hy : RSum F ts y) (ht : ∀ t ∈ ts, |t| ≤ F.max) (hn : ((ts.length - 1 : ℕ) : ℚ) * F.u < 1)
    (hS : (ts.map abs).sum ≤ S)
    (hfit : powUp F (ts.length - 1) * ((1 + F.u) * S + ts.length * F.eta +
      ((ts.length - 1 : ℕ) : ℚ) * F.eta) ≤ F.max) :
    |y - ts.sum| ≤ dotDelta F ts.length S := by
  set P := powUp F (ts.length - 1)
  have hA0 : 0 ≤ (ts.map abs).sum := List.sum_nonneg (by simp)
  have hT := pow_le_powUp hu hn
  have hT1 : 1 ≤ (1 + F.u) ^ (ts.length - 1) := one_le_pow₀ (by linarith)
  have hm : (0 : ℚ) ≤ (ts.length - 1 : ℕ) := Nat.cast_nonneg _
  have hl : (0 : ℚ) ≤ ts.length := Nat.cast_nonneg _
  have hu1 : 0 ≤ 1 + F.u := by linarith
  have hA' : (1 + F.u) * (ts.map abs).sum ≤ (1 + F.u) * S := mul_le_mul_of_nonneg_left hS hu1
  have c0 : 0 ≤ (1 + F.u) * (ts.map abs).sum + ts.length * F.eta +
      (ts.length - 1 : ℕ) * F.eta := by
    have := mul_nonneg hu1 hA0; have := mul_nonneg hl he; have := mul_nonneg hm he; linarith
  have hfit' : (1 + F.u) ^ (ts.length - 1) * ((1 + F.u) * (ts.map abs).sum +
      ts.length * F.eta + (ts.length - 1 : ℕ) * F.eta) ≤ F.max :=
    le_trans (mul_le_mul hT (by linarith) c0 (by linarith)) hfit
  have e := RSum.err hu he hy ht hfit'
  have k1 : ((1 + F.u) ^ (ts.length - 1) - 1) * ((1 + F.u) * (ts.map abs).sum +
      ts.length * F.eta) ≤ (P - 1) * ((1 + F.u) * S + ts.length * F.eta) := by
    have := mul_nonneg hu1 hA0; have := mul_nonneg hl he
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have k2 : ((ts.length - 1 : ℕ) : ℚ) * (1 + F.u) ^ (ts.length - 1) * F.eta ≤
      (ts.length - 1 : ℕ) * P * F.eta :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT hm) he
  have k3 := mul_le_mul_of_nonneg_left hS hu
  unfold dotDelta
  linarith

lemma zip_abs_le : ∀ (r v : List ℚ) {W : ℚ}, 0 ≤ W → (∀ z ∈ v, |z| ≤ W) →
    ((List.zipWith (· * ·) r v).map abs).sum ≤ (r.map abs).sum * W
  | [], _, _, _, _ => by simp
  | c :: r, [], W, hW, _ => by
    simp only [List.zipWith_nil_right, List.map_nil, List.sum_nil]
    exact mul_nonneg (List.sum_nonneg (by simp)) hW
  | c :: r, z :: v, W, hW, hv => by
    have ih := zip_abs_le r v hW (fun y hy => hv y (by simp [hy]))
    have k := mul_le_mul_of_nonneg_left (hv z (by simp)) (abs_nonneg c)
    simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, abs_mul, add_mul]
    linarith

lemma zip_mem_le {M : ℚ} : ∀ (r v : List ℚ) {W : ℚ}, (∀ c ∈ r, |c| * W ≤ M) →
    (∀ z ∈ v, |z| ≤ W) → ∀ t ∈ List.zipWith (· * ·) r v, |t| ≤ M
  | [], _, _, _, _ => by simp
  | _ :: _, [], _, _, _ => by simp
  | c :: r, z :: v, W, hr, hv => by
    intro t ht
    simp only [List.zipWith_cons_cons, List.mem_cons] at ht
    rcases ht with rfl | ht
    · rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hv z (by simp)) (abs_nonneg c)).trans (hr c (by simp))
    · exact zip_mem_le r v (fun c hc => hr c (by simp [hc])) (fun y hy => hv y (by simp [hy]))
        t ht

lemma zip_diff_le {E : ℚ} (hE : 0 ≤ E) : ∀ (r : List ℚ) {xh x : List ℚ},
    List.Forall₂ (fun a b => |a - b| ≤ E) xh x →
    |(List.zipWith (· * ·) r xh).sum - (List.zipWith (· * ·) r x).sum| ≤ (r.map abs).sum * E
  | [], _, _, _ => by simp
  | c :: r, [], [], _ => by
    simp only [List.zipWith_nil_right, List.sum_nil, sub_self, abs_zero]
    exact mul_nonneg (List.sum_nonneg (by simp)) hE
  | c :: r, a :: xh, b :: x, h => by
    obtain ⟨h1, h2⟩ := List.forall₂_cons.mp h
    have ih := zip_diff_le hE r h2
    simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons, add_mul]
    rw [show c * a + (List.zipWith (· * ·) r xh).sum - (c * b + (List.zipWith (· * ·) r x).sum)
      = c * (a - b) + ((List.zipWith (· * ·) r xh).sum - (List.zipWith (· * ·) r x).sum) by ring]
    have k := mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
    have := abs_add_le (c * (a - b)) ((List.zipWith (· * ·) r xh).sum -
      (List.zipWith (· * ·) r x).sum)
    rw [abs_mul] at this
    linarith

/-- **One row of the recurrence**: from `|x̂ⱼ| ≤ X`, `|x̂ⱼ − xⱼ| ≤ E` and `|uⱼ| ≤ U`, the row's
computed value and its error are within the bounds of `recRow`. -/
theorem recRow_spec {F : Fmt} (hu : 0 ≤ F.u) (he : 0 ≤ F.eta) {ra rb xh x u : List ℚ}
    {X E U y : ℚ} {q : ℚ × ℚ} (hX : 0 ≤ X) (hE : 0 ≤ E) (hU : 0 ≤ U)
    (hla : ra.length = xh.length) (hlb : rb.length = u.length)
    (hxb : ∀ z ∈ xh, |z| ≤ X) (hxe : List.Forall₂ (fun a b => |a - b| ≤ E) xh x)
    (hub : ∀ z ∈ u, |z| ≤ U)
    (hy : RSum F (List.zipWith (· * ·) (ra ++ rb) (xh ++ u)) y)
    (h : recRow F ra rb X E U = some q) :
    |y| ≤ q.1 ∧ |y - (List.zipWith (· * ·) (ra ++ rb) (x ++ u)).sum| ≤ q.2 := by
  unfold recRow at h
  dsimp only at h
  split_ifs at h with hc
  obtain ⟨_, hn, hra, hrb, hfit⟩ := hc
  cases h
  have hlx : ra.length = x.length := hla.trans hxe.length_eq
  set ts := List.zipWith (· * ·) (ra ++ rb) (xh ++ u)
  have hts : ts = List.zipWith (· * ·) ra xh ++ List.zipWith (· * ·) rb u :=
    List.zipWith_append hla
  have hlen : ts.length = ra.length + rb.length := by
    simp [hts, hla, hlb]
  set a := absSumUp ra
  set S := upQ (a * X + absSumUp rb * U)
  have hsa := abs_sum_le_absSumUp ra
  have hsb := abs_sum_le_absSumUp rb
  have z1 := zip_abs_le ra xh hX hxb
  have z2 := zip_abs_le rb u hU hub
  have hS : (ts.map abs).sum ≤ S := by
    have := le_upQ (a * X + absSumUp rb * U)
    have m1 := mul_le_mul_of_nonneg_right hsa hX
    have m2 := mul_le_mul_of_nonneg_right hsb hU
    rw [hts, List.map_append, List.sum_append]
    linarith
  have ht : ∀ t ∈ ts, |t| ≤ F.max := by
    intro t htm
    rw [hts, List.mem_append] at htm
    rcases htm with htm | htm
    · refine zip_mem_le ra xh (fun c hc => ?_) hxb t htm
      have := List.all_eq_true.mp hra c hc
      simpa [qabs_eq] using this
    · refine zip_mem_le rb u (fun c hc => ?_) hub t htm
      have := List.all_eq_true.mp hrb c hc
      simpa [qabs_eq] using this
  have d := dot_core hu he hy ht (by rwa [hlen]) hS (by rw [hlen]; exact_mod_cast hfit)
  rw [hlen] at d
  set δ := dotDelta F (ra.length + rb.length) S
  constructor
  · have k1 : |ts.sum| ≤ (ts.map abs).sum := abs_sum_le ts
    have k2 := abs_sub_abs_le_abs_sub y ts.sum
    refine le_trans ?_ (le_upQ _)
    linarith
  · have hex : (List.zipWith (· * ·) (ra ++ rb) (x ++ u)).sum =
        (List.zipWith (· * ·) ra x).sum + (List.zipWith (· * ·) rb u).sum := by
      rw [List.zipWith_append hlx, List.sum_append]
    have hts' : ts.sum = (List.zipWith (· * ·) ra xh).sum + (List.zipWith (· * ·) rb u).sum := by
      rw [hts, List.sum_append]
    have k := zip_diff_le hE ra hxe
    have m := mul_le_mul_of_nonneg_right hsa hE
    have := abs_add_le (y - ts.sum) (ts.sum - (List.zipWith (· * ·) (ra ++ rb) (x ++ u)).sum)
    rw [show y - ts.sum + (ts.sum - (List.zipWith (· * ·) (ra ++ rb) (x ++ u)).sum) =
      y - (List.zipWith (· * ·) (ra ++ rb) (x ++ u)).sum by ring] at this
    rw [hts', hex, show (List.zipWith (· * ·) ra xh).sum + (List.zipWith (· * ·) rb u).sum -
      ((List.zipWith (· * ·) ra x).sum + (List.zipWith (· * ·) rb u).sum) =
      (List.zipWith (· * ·) ra xh).sum - (List.zipWith (· * ·) ra x).sum by ring] at this
    rw [hts'] at d
    refine le_trans ?_ (le_upQ _)
    rw [hex]
    linarith

/-- `v'` may be one step of `x' = A x + B u` computed in `F` from `v = x̂ ++ u`: each component
the dot product of the row of `[A B]` with `v`, products rounded or fused, in any order. -/
def RecStep (F : Fmt) (A B : List (List ℚ)) (v v' : List ℚ) : Prop :=
  List.Forall₂ (fun (r : List ℚ × List ℚ) y => RSum F (List.zipWith (· * ·) (r.1 ++ r.2) v) y)
    (A.zip B) v'

/-- The exact step `A x + B u`, from `v = x ++ u`. -/
def recExact (A B : List (List ℚ)) (v : List ℚ) : List ℚ :=
  (A.zip B).map fun r => (List.zipWith (· * ·) (r.1 ++ r.2) v).sum

/-- **One step of the recurrence**: from the bounds `X`, `E` on the state and its error, the
next computed state and its error are within the bounds of `recStepUp`. -/
theorem recStepUp_spec {F : Fmt} (hu : 0 ≤ F.u) (he : 0 ≤ F.eta) {xh x u : List ℚ}
    {X E U : ℚ} (hX : 0 ≤ X) (hE : 0 ≤ E) (hU : 0 ≤ U)
    (hxb : ∀ z ∈ xh, |z| ≤ X) (hxe : List.Forall₂ (fun a b => |a - b| ≤ E) xh x)
    (hub : ∀ z ∈ u, |z| ≤ U) :
    ∀ {A B : List (List ℚ)} {q : ℚ × ℚ} {xh' : List ℚ}, recStepUp F A B X E U = some q →
      (∀ ra ∈ A, ra.length = xh.length) → (∀ rb ∈ B, rb.length = u.length) →
      RecStep F A B (xh ++ u) xh' →
      (∀ z ∈ xh', |z| ≤ q.1) ∧
        List.Forall₂ (fun a b => |a - b| ≤ q.2) xh' (recExact A B (x ++ u)) ∧
        0 ≤ q.1 ∧ 0 ≤ q.2
  | [], [], q, xh', h, _, _, hs => by
    simp only [recStepUp, Option.some.injEq] at h
    subst h
    have : xh' = [] := by simpa [RecStep] using hs
    subst this
    simp [recExact]
  | ra :: A, rb :: B, q, xh', h, hla, hlb, hs => by
    simp only [recStepUp] at h
    obtain ⟨q1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q2, h2, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [RecStep, List.zip_cons_cons] at hs
    obtain ⟨y, ys, hy, hys, rfl⟩ := List.forall₂_cons_left_iff.mp hs
    obtain ⟨r1, r2⟩ := recRow_spec hu he hX hE hU (hla ra (by simp)) (hlb rb (by simp)) hxb hxe
      hub hy h1
    obtain ⟨i1, i2, i3, i4⟩ := recStepUp_spec hu he hX hE hU hxb hxe hub h2
      (fun r hr => hla r (by simp [hr])) (fun r hr => hlb r (by simp [hr])) hys
    refine ⟨?_, ?_, le_trans i3 (le_max_right _ _), le_trans i4 (le_max_right _ _)⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact r1.trans (le_max_left _ _)
      · exact (i1 z hz).trans (le_max_right _ _)
    · simp only [recExact, List.zip_cons_cons, List.map_cons]
      refine List.Forall₂.cons (r2.trans (le_max_left _ _)) ?_
      exact i2.imp fun _ _ k => k.trans (le_max_right _ _)
  | [], _ :: _, _, _, h, _, _, _ => by simp [recStepUp] at h
  | _ :: _, [], _, _, h, _, _, _ => by simp [recStepUp] at h

/-- The exact states of `x_{t+1} = A x_t + B u_t` from `x₀`. -/
def recTraj (A B : List (List ℚ)) (x0 : List ℚ) (u : ℕ → List ℚ) : ℕ → List ℚ
  | 0 => x0
  | t + 1 => recExact A B (recTraj A B x0 u t ++ u t)

lemma maxAbs_spec (xs : List ℚ) : 0 ≤ maxAbs xs ∧ ∀ z ∈ xs, |z| ≤ maxAbs xs := by
  have key : ∀ (l : List ℚ) (m : ℚ), m ≤ l.foldl (fun m x => max m (qabs x)) m ∧
      ∀ z ∈ l, |z| ≤ l.foldl (fun m x => max m (qabs x)) m := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro m
      obtain ⟨h1, h2⟩ := ih (max m (qabs a))
      refine ⟨le_trans (le_max_left _ _) h1, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · rw [← qabs_eq]; exact le_trans (le_max_right _ _) h1
      · exact h2 z hz
  exact ⟨(key xs 0).1, (key xs 0).2⟩

/-- The state at time `t` within `X` and its error within `E`, with `n` components. -/
def RecBnd (n : ℕ) (X E : ℚ) (xh x : List ℚ) : Prop :=
  xh.length = n ∧ (∀ z ∈ xh, |z| ≤ X) ∧ List.Forall₂ (fun a b => |a - b| ≤ E) xh x

section Runs

variable {F : Fmt} {A B : List (List ℚ)} {x0 : List ℚ} {U : ℚ} {xh u : ℕ → List ℚ}

lemma recBnd_step (hu : 0 ≤ F.u) (he : 0 ≤ F.eta) (hU : 0 ≤ U)
    (hA : A.length = x0.length) (hB : B.length = x0.length)
    (hla : ∀ ra ∈ A, ra.length = x0.length)
    (hub : ∀ t, ∀ z ∈ u t, |z| ≤ U) (hlu : ∀ t, ∀ rb ∈ B, rb.length = (u t).length)
    (hrun : ∀ t, RecStep F A B (xh t ++ u t) (xh (t + 1))) {t : ℕ} {X E : ℚ} {q : ℚ × ℚ}
    (hX : 0 ≤ X) (hE : 0 ≤ E) (hb : RecBnd x0.length X E (xh t) (recTraj A B x0 u t))
    (hq : recStepUp F A B X E U = some q) :
    RecBnd x0.length q.1 q.2 (xh (t + 1)) (recTraj A B x0 u (t + 1)) ∧ 0 ≤ q.1 ∧ 0 ≤ q.2 := by
  obtain ⟨hl, hxb, hxe⟩ := hb
  obtain ⟨k1, k2, k3, k4⟩ := recStepUp_spec hu he hX hE hU hxb hxe (hub t) hq
    (fun ra hr => (hla ra hr).trans hl.symm) (hlu t) (hrun t)
  refine ⟨⟨?_, k1, k2⟩, k3, k4⟩
  rw [← (hrun t).length_eq, List.length_zip, hA, hB, min_self]

/-- **A recurrence over a horizon**: with the bounds of `recHorizon`, every computed state up to
`k` more steps is within `r` of the exact one, and `m ≤ r`. -/
lemma recHorizon_spec (hu : 0 ≤ F.u) (he : 0 ≤ F.eta) (hU : 0 ≤ U)
    (hA : A.length = x0.length) (hB : B.length = x0.length)
    (hla : ∀ ra ∈ A, ra.length = x0.length)
    (hub : ∀ t, ∀ z ∈ u t, |z| ≤ U) (hlu : ∀ t, ∀ rb ∈ B, rb.length = (u t).length)
    (hrun : ∀ t, RecStep F A B (xh t ++ u t) (xh (t + 1))) :
    ∀ (k t : ℕ) {X E m r : ℚ}, recHorizon F A B U k X E m = some r → 0 ≤ X → 0 ≤ E → E ≤ m →
      RecBnd x0.length X E (xh t) (recTraj A B x0 u t) →
      m ≤ r ∧ ∀ s ≤ k, List.Forall₂ (fun a b => |a - b| ≤ r) (xh (t + s))
        (recTraj A B x0 u (t + s))
  | 0, t, X, E, m, r, h, _, _, hEm, hb => by
    simp only [recHorizon, Option.some.injEq] at h
    subst h
    refine ⟨le_rfl, fun s hs => ?_⟩
    obtain rfl : s = 0 := by omega
    exact hb.2.2.imp fun _ _ k => k.trans hEm
  | k + 1, t, X, E, m, r, h, hX, hE, hEm, hb => by
    simp only [recHorizon] at h
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hb', hq1, hq2⟩ := recBnd_step hu he hU hA hB hla hub hlu hrun hX hE hb hq
    obtain ⟨hm, hs⟩ := recHorizon_spec hu he hU hA hB hla hub hlu hrun k (t + 1) h hq1 hq2
      (le_max_right _ _) hb'
    refine ⟨(le_max_left _ _).trans hm, fun s hsk => ?_⟩
    rcases s with _ | s
    · exact hb.2.2.imp fun _ _ k => (k.trans hEm).trans ((le_max_left _ _).trans hm)
    · have := hs s (by omega)
      rwa [show t + 1 + s = t + (s + 1) by omega] at this

/-- **A recurrence for ever**: if one step keeps `|x̂| ≤ X` and the error at most `E`, every
computed state is within `E` of the exact one. -/
lemma recInvariant_spec (hu : 0 ≤ F.u) (he : 0 ≤ F.eta) (hU : 0 ≤ U)
    (hA : A.length = x0.length) (hB : B.length = x0.length)
    (hla : ∀ ra ∈ A, ra.length = x0.length)
    (hub : ∀ t, ∀ z ∈ u t, |z| ≤ U) (hlu : ∀ t, ∀ rb ∈ B, rb.length = (u t).length)
    (hrun : ∀ t, RecStep F A B (xh t ++ u t) (xh (t + 1))) {X E : ℚ} {q : ℚ × ℚ}
    (hX : 0 ≤ X) (hE : 0 ≤ E) (hq : recStepUp F A B X E U = some q) (hqX : q.1 ≤ X)
    (hqE : q.2 ≤ E) (h0 : RecBnd x0.length X E (xh 0) (recTraj A B x0 u 0)) :
    ∀ t, RecBnd x0.length X E (xh t) (recTraj A B x0 u t)
  | 0 => h0
  | t + 1 => by
    obtain ⟨⟨hl, hxb, hxe⟩, -, -⟩ := recBnd_step hu he hU hA hB hla hub hlu hrun hX hE
      (recInvariant_spec hu he hU hA hB hla hub hlu hrun hX hE hq hqX hqE h0 t) hq
    exact ⟨hl, fun z hz => (hxb z hz).trans hqX, hxe.imp fun _ _ k => k.trans hqE⟩

/-- **The checker's bound on a recurrence**: if `recErrUp F A B x0 U steps X E = some r`, every
run in `F` of `x_{t+1} = A x_t + B u_t` from `x₀`, with any inputs `|u_t| ≤ U`, computes each
state within `r` of the exact one: at every step up to `steps`, or at every step if `steps` is
not given. -/
theorem recErrUp_spec {steps : Option ℕ} {X E r : ℚ}
    (h : recErrUp F A B x0 U steps X E = some r) (hx0 : xh 0 = x0)
    (hub : ∀ t, ∀ z ∈ u t, |z| ≤ U) (hlu : ∀ t, ∀ rb ∈ B, rb.length = (u t).length)
    (hrun : ∀ t, RecStep F A B (xh t ++ u t) (xh (t + 1))) (t : ℕ)
    (ht : ∀ k, steps = some k → t ≤ k) :
    List.Forall₂ (fun a b => |a - b| ≤ r) (xh t) (recTraj A B x0 u t) := by
  have refl : List.Forall₂ (fun a b => |a - b| ≤ 0) x0 x0 :=
    List.forall₂_same.mpr fun a _ => by simp
  obtain ⟨m0, hm0⟩ := maxAbs_spec x0
  unfold recErrUp at h
  split at h
  case isFalse => cases h
  rename_i hc
  obtain ⟨hu, he, hU, hA, hB, hla, -⟩ := hc
  have hla' : ∀ ra ∈ A, ra.length = x0.length := by
    intro ra hr
    have := List.all_eq_true.mp hla ra hr
    simpa using this
  cases steps with
  | some k =>
    have h0 : RecBnd x0.length (maxAbs x0) 0 (xh 0) (recTraj A B x0 u 0) := by
      rw [hx0]; exact ⟨rfl, hm0, refl⟩
    have := (recHorizon_spec hu he hU hA hB hla' hub hlu hrun k 0 h m0 le_rfl le_rfl h0).2 t
      (ht k rfl)
    simpa using this
  | none =>
    simp only at h
    split at h
    case isFalse => cases h
    rename_i hc2
    obtain ⟨hX, hE, hxX⟩ := hc2
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    case isFalse => cases h
    rename_i hc3
    cases h
    have h0 : RecBnd x0.length X E (xh 0) (recTraj A B x0 u 0) := by
      rw [hx0]
      exact ⟨rfl, fun z hz => (hm0 z hz).trans hxX, refl.imp fun _ _ k => k.trans hE⟩
    exact (recInvariant_spec hu he hU hA hB hla' hub hlu hrun hX hE hq hc3.1 hc3.2 h0 t).2.2

end Runs

/-- **The model holds for IEEE rounding to nearest**: in the binary format of precision `p ≥ 1`
and greatest exponent `emax`, rounding an exact result `x` to nearest, ties to even
(`Englib.Float.Binary.roundRaw`, the rounding of IEEE 754 for finite results), satisfies
`Rounds (Fmt.binary p emax)`. So an evaluation in which each operation is rounded this way, and
none overflows, is one of those `EvalF` describes. -/
theorem rounds_roundRaw {p emax : ℕ} (hp : 1 ≤ p) (x : ℚ) :
    Rounds (Fmt.binary p emax) x ((Float.Binary.mk p emax).roundRaw x) := fun _ =>
  Float.Binary.roundRaw_err ⟨p, emax⟩ hp x

/-- **Every rounding direction satisfies its model**: rounding in the direction `d` in the
binary format of precision `p ≥ 1` and greatest exponent `emax` satisfies `Rounds` for the model
`(Fmt.binary p emax).withDir d` (the same as rounding to nearest for `.tiesToEven`, twice its
`u` and `eta` for the directed roundings). -/
theorem rounds_roundDirRaw {p emax : ℕ} (hp : 1 ≤ p) (d : Dir) (x : ℚ) :
    Rounds ((Fmt.binary p emax).withDir d) x ((Float.Binary.mk p emax).roundDirRaw d x) := by
  have dir : ∀ d : Dir,
      Rounds (Fmt.binary p emax).directed x ((Float.Binary.mk p emax).roundDirRaw d x) := by
    intro d _
    have := Float.Binary.roundDirRaw_err ⟨p, emax⟩ hp d x
    simp only [Fmt.directed, Fmt.binary]
    simpa [Float.Binary.u, Float.Binary.eta, mul_assoc] using this
  cases d with
  | tiesToEven => exact rounds_roundRaw hp x
  | towardPositive => exact dir _
  | towardNegative => exact dir _
  | towardZero => exact dir _


/-- **A looser model**: a rounding that satisfies the model `F` satisfies every model with larger
relative and absolute errors and a smaller largest number. -/
theorem Rounds.mono {F G : Fmt} (hu : F.u ≤ G.u) (he : F.eta ≤ G.eta) (hm : G.max ≤ F.max)
    {x y : ℚ} (h : Rounds F x y) : Rounds G x y := fun hx => by
  have := h (hx.trans hm)
  nlinarith [abs_nonneg x]

/-- The relative and absolute errors of a model of rounding `d` in a binary format are not
negative. -/
theorem withDir_nonneg (p emax : ℕ) (d : Dir) :
    0 ≤ ((Fmt.binary p emax).withDir d).u ∧ 0 ≤ ((Fmt.binary p emax).withDir d).eta := by
  cases d <;> simp only [Fmt.withDir, Fmt.directed, Fmt.binary] <;> constructor <;> positivity

/-- **A wider format satisfies the model of a narrower one**: rounding in any direction in a
binary format of precision `p' ≥ p` and greatest exponent `emax' ≥ emax` satisfies the model of
the format of precision `p ≥ 1` and greatest exponent `emax` (a smaller unit roundoff, smaller
subnormal numbers, a larger largest number). -/
theorem rounds_binary_mono {p p' emax emax' : ℕ} (hp : 1 ≤ p) (hpp : p ≤ p')
    (he : emax ≤ emax') (d : Dir) {x y : ℚ}
    (h : Rounds ((Fmt.binary p' emax').withDir d) x y) :
    Rounds ((Fmt.binary p emax).withDir d) x y := by
  have pu : (1 : ℚ) / 2 ^ p' ≤ 1 / 2 ^ p :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hpp)
  have pe : (1 : ℚ) / 2 ^ (p' + emax' - 1) ≤ 1 / 2 ^ (p + emax - 1) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have p2 : (2 : ℚ) / 2 ^ p' ≤ 2 / 2 ^ p :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) hpp)
  have p1 : (2 : ℚ) / 2 ^ p ≤ 1 := by
    rw [div_le_one (by positivity)]
    calc (2 : ℚ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp
  have pm : (2 - 2 / 2 ^ p : ℚ) * 2 ^ emax ≤ (2 - 2 / 2 ^ p') * 2 ^ emax' :=
    mul_le_mul (by linarith) (pow_le_pow_right₀ (by norm_num) he) (by positivity)
      (by linarith)
  cases d <;> simp only [Fmt.withDir, Fmt.directed, Fmt.binary] at h ⊢ <;>
    exact h.mono (by linarith) (by linarith) pm

/-- **Flushing to zero**: a result rounded in the direction `d` in the binary format `B`
(`p ≥ 1`), then replaced by `0` when it, or the exact result, is smaller in magnitude than the
least positive normal number, satisfies the model of the direction with the least positive
normal number added to its absolute error (`Fmt.flush`). This covers the usual modes that flush
subnormal results to zero (tiny before or after rounding); a subnormal operand read as zero is
an input of the computation, given as the program holds it. -/
theorem rounds_flush (B : Binary) (hp : 1 ≤ B.p) (d : Dir) {x y : ℚ}
    (h : y = B.roundDirRaw d x ∨
      y = 0 ∧ (|x| < B.minNormal ∨ |B.roundDirRaw d x| < B.minNormal)) :
    Rounds ((B.fmt.withDir d).flush B.minNormal) x y := by
  obtain ⟨p, emax⟩ := B
  intro hx
  have r := rounds_roundDirRaw (emax := emax) hp d x hx
  obtain ⟨hu, he⟩ := withDir_nonneg p emax d
  have ht : 0 ≤ (Binary.minNormal ⟨p, emax⟩) := by simp only [Binary.minNormal]; positivity
  simp only [Fmt.flush, Binary.fmt] at hx r hu he ⊢
  have ax := abs_nonneg x
  have hux : 0 ≤ ((Fmt.binary p emax).withDir d).u * |x| := mul_nonneg hu ax
  rcases h with rfl | ⟨rfl, hs | hs⟩
  · linarith
  · rw [zero_sub, abs_neg]; linarith
  · rw [zero_sub, abs_neg]
    have := abs_sub_abs_le_abs_sub x ((Binary.mk p emax).roundDirRaw d x)
    rw [abs_sub_comm] at this
    linarith

/-- **Double rounding**: a result rounded in the model `W`, then again in the model `F`,
satisfies the model `Fmt.twice W F` (relative and absolute errors of `W` not negative, relative
error of `F` not negative). -/
theorem rounds_twice {W F : Fmt} (hW : 0 ≤ W.u) (hF : 0 ≤ F.u) {x y z : ℚ}
    (h₁ : Rounds W x y) (h₂ : Rounds F y z) : Rounds (W.twice F) x z := by
  intro hx
  simp only [Fmt.twice, le_min_iff] at hx ⊢
  have e₁ := h₁ hx.1
  have hy : |y| ≤ (1 + W.u) * |x| + W.eta := by
    have := abs_sub_abs_le_abs_sub y x
    linarith
  have hyF : |y| ≤ F.max := by
    have := (le_div_iff₀ (by linarith)).1 hx.2
    linarith
  have e₂ := h₂ hyF
  have := mul_le_mul_of_nonneg_left hy hF
  calc |z - x| ≤ |z - y| + |y - x| := abs_sub_le z y x
    _ ≤ (W.u + F.u + W.u * F.u) * |x| + (W.eta * (1 + F.u) + F.eta) := by nlinarith

/-- **A result rounded once** satisfies the model of double rounding `Fmt.twice W F` too (all
errors not negative): a program may keep some intermediate results in `W` and store others in
`F`. -/
theorem Rounds.twice_left {W F : Fmt} (hW : 0 ≤ W.u) (hWe : 0 ≤ W.eta) (hF : 0 ≤ F.u)
    (hFe : 0 ≤ F.eta) {x y : ℚ} (h : Rounds W x y) : Rounds (W.twice F) x y := by
  intro hx
  simp only [Fmt.twice, le_min_iff] at hx ⊢
  have := h hx.1
  have := mul_nonneg (mul_nonneg hW hF) (abs_nonneg x)
  have := mul_nonneg hF (abs_nonneg x)
  nlinarith


/-- **`E4M3` satisfies its model** (OCP 8-bit Floating Point Specification (OFP8), Revision 1.0,
2023, clause 5.2.1): rounding `x` to nearest, ties to even, on the grid of `E4M3` (precision 4,
`emin` −6, the exponent unbounded above) satisfies `Rounds Fmt.e4m3`, and for `|x| ≤ 448` the
result is a number of the grid at most 448 in magnitude, so an `E4M3` number: the conversion of
the specification, in both saturation modes, since nothing exceeds 448. -/
theorem rounds_e4m3 (x : ℚ) :
    Rounds Fmt.e4m3 x (Binary.e4m3Grid.roundRaw x) ∧
      (|x| ≤ Binary.e4m3Max → Binary.e4m3Grid.IsFloat (Binary.e4m3Grid.roundRaw x) ∧
        |Binary.e4m3Grid.roundRaw x| ≤ Binary.e4m3Max) := by
  have hp : 1 ≤ Binary.e4m3Grid.p := by decide
  refine ⟨fun _ => ?_, fun hx => ⟨Binary.isFloat_roundRaw _ hp x, ?_⟩⟩
  · simpa [Fmt.e4m3, Binary.fmt, Fmt.binary, Binary.u, Binary.eta] using
      Binary.roundRaw_err Binary.e4m3Grid hp x
  · refine Binary.abs_roundRaw_le_of_isFloat _ ⟨7, 6, ?_, by decide, by decide⟩ hx
    norm_num [Binary.e4m3Max]

end Float

end Englib
