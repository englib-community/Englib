/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Rounded.Defs
public import Englib.Core.Float
public import Englib.Core.NeuralNet
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Feed-forward ReLU networks in floating point: bounds on the outputs over a box of inputs

`Englib.Core.NeuralNet` bounds the outputs of a ReLU network in exact arithmetic. A network run
in floating point rounds every product and every sum, so its outputs differ from the exact ones.
This module bounds the outputs of the network **as run**, for every way of rounding allowed by
the format and every order of summation.

**The model of floating point.** A format `F` (`Fmt`) has a unit roundoff `u`, an absolute error
`eta` and a largest finite number `max`. An operation whose exact result is `x`, with
`|x| ≤ max`, gives a number `y` with `|y − x| ≤ u |x| + eta` (`Rounds`): that is what rounding
to nearest does in a binary format, `eta` covering the subnormal numbers. Above `max`, nothing is
assumed (the result may overflow); the checks make sure no exact result goes there.

**The model of a row.** The output of a row `w`, bias `b`, input `x` (`Neuron`) is any sum, in
any order and grouping (`TSum`: a binary tree over any permutation), of the bias and the rounded
products `w_i x_i`, each addition rounded. A product may be exact: a fused multiply-add rounds the
product and the sum once, which this covers. `max 0` is exact in floating point. The network
(`EvalF`) chains its layers, as `eval` does.

**The bound.** For a sum of `k` terms, `|r − Σ t| ≤ ((1 + u)^(k−1) − 1) Σ |t| +
(k − 1)(1 + u)^(k−1) eta` (`TSum.err`), whatever the order: each term goes through at most
`k − 1` roundings. With `(1 + u)^n ≤ 1 / (1 − n u)` (`pow_le_inv`) and the bounds of the box,
each row's output lies within `rowErr` of its exact range (`neuron_mem`).

## Main definitions

* `NeuralNet.Rounds`, `NeuralNet.TSum`, `NeuralNet.Neuron`, `NeuralNet.LayerF`,
  `NeuralNet.EvalF`: the network as run in floating point.

## Main statements

* `NeuralNet.TSum.err`: **the error of a floating-point sum in any order**.
* `NeuralNet.evalF_mem_boundsF`: **every input in the box gives, in floating point, an output in
  the propagated box**, whatever the order of the sums.
* `NeuralNet.evalF_mem_of_cells`: the same on a split of the box.
* `NeuralNet.rounds_roundRaw`: the model holds for rounding to nearest as IEEE 754 defines it
  (`Englib.Float.Binary.roundRaw`), so it is proved, not assumed, for the binary formats.

## Implementation notes

The model of the format is the usual model of rounding to nearest, proved for rounding to nearest
in the binary formats (`rounds_roundRaw`); the format's parameters are those of IEEE 754-2019
(`Fmt.binary64` and the others). Not modelled: other rounding directions, flushing subnormal
numbers to zero, formats with less precision in the sums than in the products (the sums are
assumed in the format `F`), and compilers that change the operations (for example an approximate
reciprocal). Whether the deployed program does what the model says is evidence
the checker cannot give.

## Tags

neural network, ReLU, floating point, rounding error, IEEE 754, interval bound propagation

## Summary

- Contents: rounding to nearest in a binary format, sums in any order, ReLU networks run in
  floating point
- Results: **every input in a box gives, in floating point, an output within the computed bounds**
-/

@[expose] public section

namespace Englib

namespace NeuralNet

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

/-- `y` may be the floating-point output of the row `w`, bias `b`, at the input `x`: a sum of the
bias and of rounded products. -/
def Neuron (F : Fmt) (w x : List ℚ) (b y : ℚ) : Prop :=
  ∃ ps : List ℚ, List.Forall₂ (Rounds F) (List.zipWith (· * ·) w x) ps ∧ TSum F (b :: ps) y

/-- `y` may be the floating-point output of the layer `L` at the input `x`. -/
def LayerF (F : Fmt) (L : Layer) (x y : List ℚ) : Prop :=
  List.Forall₂ (fun (r : List ℚ × ℚ) yi => Neuron F r.1 x r.2 yi) (L.W.zip L.b) y

/-- `y` may be the floating-point output of the network at the input `x` (`max 0` is exact). -/
def EvalF (F : Fmt) : List Layer → List ℚ → List ℚ → Prop
  | [], x, y => y = x
  | [L], x, y => LayerF F L x y
  | L :: L' :: Ls, x, y => ∃ z, LayerF F L x z ∧ EvalF F (L' :: Ls) (relu z) y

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

/-- An input of the box has its length. -/
lemma inBox_length : ∀ {l u x : List ℚ}, InBox l u x → x.length = l.length
  | [], [], [], _ => rfl
  | _ :: _, _ :: _, _ :: _, ⟨_, _, h⟩ => by simp [inBox_length h]

/-- A term is at most the sum of the absolute values. -/
lemma abs_le_sum_abs {l : List ℚ} {t : ℚ} (h : t ∈ l) : |t| ≤ (l.map abs).sum :=
  List.single_le_sum (fun _ hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg y) _ (List.mem_map_of_mem h)

/-- The products of a row with an input of the box: their sum is the dot product, the sum of
their absolute values is at most `sumAbs`, and there are `nProd` of them. -/
lemma prods : ∀ (w l u x : List ℚ), InBox l u x →
    (List.zipWith (· * ·) w x).sum = dot w x ∧
    ((List.zipWith (· * ·) w x).map abs).sum ≤ sumAbs w l u ∧
    (List.zipWith (· * ·) w x).length = nProd w l
  | [], _, _, _, _ => by simp [sumAbs, dot, nProd]
  | _ :: _, [], [], [], _ => by simp [sumAbs, dot, nProd]
  | w :: ws, l :: ls, u :: us, x :: xs, ⟨hl, hu, h⟩ => by
    obtain ⟨i1, i2, i3⟩ := prods ws ls us xs h
    refine ⟨by simp [dot], ?_, ?_⟩
    · simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, sumAbs, qabs_eq]
      have : |w * x| ≤ max |w * l| |w * u| := by
        rcases le_total 0 w with hw | hw
        · exact abs_le_max_abs_abs (mul_le_mul_of_nonneg_left hl hw)
            (mul_le_mul_of_nonneg_left hu hw)
        · rw [max_comm]
          exact abs_le_max_abs_abs (mul_le_mul_of_nonpos_left hu hw)
            (mul_le_mul_of_nonpos_left hl hw)
      linarith
    · have hx : xs.length = ls.length := inBox_length h
      simp [nProd, hx] at i3 ⊢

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

/-- **One row, in floating point**: every input in the box gives an output between `rowLo` and
`rowHi`, if `rowOk`. -/
theorem neuron_mem {F : Fmt} {w l u x : List ℚ} {b y : ℚ} (hx : InBox l u x)
    (hok : rowOk F w b l u = true) (hy : Neuron F w x b y) :
    rowLo F w b l u ≤ y ∧ y ≤ rowHi F w b l u := by
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hu, he⟩, hnu⟩, hA⟩, hP⟩ := hok
  obtain ⟨ps, hR, hT⟩ := hy
  set ts := List.zipWith (· * ·) w x
  set n := nProd w l
  set A := rowA w b l u
  set P := rowP F n
  obtain ⟨s1, s2, s3⟩ := prods w l u x hx
  have hAb : sumAbs w l u + |b| = A := by simp [A, rowA, qabs_eq]
  have hb0 : 0 ≤ |b| := abs_nonneg b
  have hts : (ts.map abs).sum ≤ A - |b| := by linarith
  have hts0 : 0 ≤ (ts.map abs).sum := List.sum_nonneg (by simp)
  obtain ⟨r1, r2, r3⟩ := rounded hR (fun t ht => by
    have := abs_le_sum_abs ht; linarith)
  rw [s3] at r1 r2 r3
  -- The bound on `(1 + u)^n`.
  have hpow : (1 + F.u) ^ n ≤ P := (pow_le_inv hu hnu).trans (le_upQ _)
  have hpow1 : 1 ≤ (1 + F.u) ^ n := one_le_pow₀ (by linarith)
  -- The terms of the sum: the bias and the rounded products.
  have hlen : (b :: ps).length - 1 = n := by simp [r3, n]
  have hS : ((b :: ps).map abs).sum ≤ rowA' F n A := by
    simp only [List.map_cons, List.sum_cons, rowA']
    nlinarith
  have hS0 : 0 ≤ ((b :: ps).map abs).sum := List.sum_nonneg (by simp)
  have hn0 : (0 : ℚ) ≤ n := Nat.cast_nonneg _
  have guard : (1 + F.u) ^ n * (((b :: ps).map abs).sum + n * F.eta) ≤ F.max := by
    refine le_trans (mul_le_mul hpow (by linarith) (by positivity) (by linarith)) hP
  have err := hT.err hu he (by rw [hlen]; exact guard)
  rw [hlen] at err
  have e1 : ((1 + F.u) ^ n - 1) * ((b :: ps).map abs).sum ≤ (P - 1) * rowA' F n A :=
    mul_le_mul (by linarith) hS hS0 (by linarith)
  have e2 : (n : ℚ) * (1 + F.u) ^ n * F.eta ≤ n * P * F.eta := by
    have := mul_le_mul_of_nonneg_left hpow hn0
    exact mul_le_mul_of_nonneg_right this he
  have e3 : F.u * (ts.map abs).sum ≤ F.u * A := mul_le_mul_of_nonneg_left (by linarith) hu
  have hsum : (b :: ps).sum = b + ps.sum := List.sum_cons
  rw [hsum] at err
  have total : |y - (b + dot w x)| ≤ rowErr F w b l u := by
    have tri := abs_add_le (y - (b + ps.sum)) (ps.sum - ts.sum)
    have q : y - (b + dot w x) = y - (b + ps.sum) + (ps.sum - ts.sum) := by rw [← s1]; ring
    simp only [rowErr]
    rw [q]
    linarith
  obtain ⟨d1, d2⟩ := dot_mem w l u x hx
  have := abs_le.1 total
  constructor
  · exact (downQ_le _).trans (by linarith)
  · exact le_trans (by linarith) (le_upQ _)

/-- The rows of a layer, in floating point. -/
lemma rows_mem {F : Fmt} {l u x : List ℚ} (hx : InBox l u x) : ∀ (W : List (List ℚ))
    (b y : List ℚ), ((W.zip b).all fun r => rowOk F r.1 r.2 l u) = true →
    List.Forall₂ (fun (r : List ℚ × ℚ) yi => Neuron F r.1 x r.2 yi) (W.zip b) y →
    InBox (List.zipWith (fun w b => rowLo F w b l u) W b)
      (List.zipWith (fun w b => rowHi F w b l u) W b) y
  | [], _, y, _, h => by cases h; simp [InBox]
  | _ :: _, [], y, _, h => by cases h; simp [InBox]
  | w :: W, bi :: b, y, hok, h => by
    cases h with
    | cons hy h =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hok
      obtain ⟨c1, c2⟩ := neuron_mem hx hok.1 hy
      exact ⟨c1, c2, rows_mem hx W b _ hok.2 h⟩

/-- **A layer in floating point maps the box into the propagated box.** -/
theorem layerF_mem {F : Fmt} (L : Layer) {l u x y : List ℚ} (hx : InBox l u x)
    (hok : layerOk F L l u = true) (hy : LayerF F L x y) : InBox (fLo F L l u) (fHi F L l u) y :=
  rows_mem hx L.W L.b y hok hy

/-- **Every input in the box gives, in floating point, an output in the propagated box**,
whatever the order of the sums, if every row met its conditions. -/
theorem evalF_mem_boundsF (F : Fmt) : ∀ (net : List Layer) {l u x y : List ℚ},
    (boundsF F net l u).1 = true → InBox l u x → EvalF F net x y →
    InBox (boundsF F net l u).2.1 (boundsF F net l u).2.2 y
  | [], _, _, _, _, _, hx, hy => by simp only [EvalF] at hy; subst hy; exact hx
  | [L], _, _, _, _, hok, hx, hy => layerF_mem L hx hok hy
  | L :: L' :: Ls, _, _, _, _, hok, hx, hy => by
    simp only [boundsF, Bool.and_eq_true] at hok ⊢
    obtain ⟨z, hz, hy⟩ := hy
    exact evalF_mem_boundsF F (L' :: Ls) hok.2 (relu_mem (layerF_mem L hx hok.1 hz)) hy

/-- **Bounds by cells, in floating point**: if every cell passes its checks and its propagated
box lies inside `[A, B]`, every input in the box `[l, u]` gives, in floating point, an output in
`[A, B]`. -/
theorem evalF_mem_of_cells (F : Fmt) (net : List Layer) {l u A B : List ℚ} {ks : List ℕ}
    (hlen : ks.length = l.length) (hk : ∀ k ∈ ks, 0 < k)
    (h : ∀ c ∈ cells l u ks, (boundsF F net c.1 c.2).1 = true ∧
      Within (boundsF F net c.1 c.2).2.1 (boundsF F net c.1 c.2).2.2 A B)
    {x y : List ℚ} (hx : InBox l u x) (hy : EvalF F net x y) : InBox A B y := by
  obtain ⟨c, hc, hcx⟩ := exists_cell hlen hk hx
  exact InBox.mono (h c hc).2 (evalF_mem_boundsF F net (h c hc).1 hcx hy)

/-- **The model holds for IEEE rounding to nearest**: in the binary format of precision `p ≥ 1`
and greatest exponent `emax`, rounding an exact result `x` to nearest, ties to even
(`Englib.Float.Binary.roundRaw`, the rounding of IEEE 754 for finite results), satisfies
`Rounds (Fmt.binary p emax)`. So an evaluation in which each operation is rounded this way, and
none overflows, is one of those `EvalF` describes. -/
theorem rounds_roundRaw {p emax : ℕ} (hp : 1 ≤ p) (x : ℚ) :
    Rounds (Fmt.binary p emax) x ((Float.Binary.mk p emax).roundRaw x) := fun _ =>
  Float.Binary.roundRaw_err ⟨p, emax⟩ hp x

end NeuralNet

end Englib
