/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Rounded.Defs
public import Englib.Core.Float.Error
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

* `NeuralNet.Neuron`, `NeuralNet.LayerF`, `NeuralNet.EvalF`: the network as run in floating
  point, on the model of `Englib.Core.Float.Error` (`Float.Rounds`, `Float.TSum`).

## Main statements

* `NeuralNet.evalF_mem_boundsF`: **every input in the box gives, in floating point, an output in
  the propagated box**, whatever the order of the sums.
* `NeuralNet.evalF_mem_of_cells`: the same on a split of the box.
* `Float.rounds_roundRaw` (in `Englib.Core.Float.Error`): the model holds for rounding to
  nearest as IEEE 754 defines it (`Englib.Float.Binary.roundRaw`), so it is proved, not
  assumed, for the binary formats.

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

open _root_.Englib.Float (Fmt Rounds TSum abs_sum_le pow_le_inv rounded)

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

end NeuralNet

end Englib
