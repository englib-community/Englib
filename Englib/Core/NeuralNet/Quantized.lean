/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Quantized.Defs
public import Englib.Core.NeuralNet
public import Englib.Core.Float
public import Englib.Core.Float.Error
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Quantised networks in integer arithmetic: bounds on the outputs over a box of inputs

Networks deployed on microcontrollers and accelerators often run in integer arithmetic: 8-bit
weights and activations, 32-bit accumulators, and a requantisation of each output (a
multiplication by a fixed-point number, a rounding, a clamp to the output type). Integer
arithmetic is exact, so such a network has no rounding error to model: given its integers, its
zero points, its multipliers and its rounding rule, it is a function, and its outputs over a box
of inputs can be bounded exactly.

**The model.** Output `i` of a layer (`qOut`) is
`clamp(lo, hi, zy + R(m_i · (b_i + Σ_j W_ij (x_j − zx))))`, with `R` a rounding to an integer
(`QRound`: to nearest with ties to even, up or away from zero; down, up or toward zero), `m_i`
the multiplier of the row (exact: `M₀ / 2^shift` for a fixed-point one), `zx`, `zy` the zero
points and `[lo, hi]` the range of the output type (with `lo = zy` the clamp is a ReLU).

**The bound.** Every step is monotone in the accumulator when `m_i ≥ 0` (`QRound.toInt_mono`,
`clamp_mono`), so the least and greatest outputs over a box come from the least and greatest
values of the accumulator (`dotLo`, `dotHi`) (`qOut_mem`). The accumulator, in any order of its
sum, stays within `accAbs` in magnitude (`acc_le`): the checker compares it with the range of
the accumulator's type.

## Main definitions

* `NeuralNet.QLayer`, `NeuralNet.qEval`: a quantised network as run in integer arithmetic.
* `NeuralNet.QRound`: the rounding of the requantisation.

## Main statements

* `NeuralNet.qEval_mem_qBounds`: **every input in the box gives an output in the propagated
  box**, if every row met its conditions.
* `NeuralNet.qEval_mem_of_cells`: the same on a split of the box.
* `NeuralNet.acc_le`: every partial sum of an accumulator stays within the checked bound.

## Implementation notes

The weights, biases and zero points are fractions in the model; a deployed network has integers,
and the inputs between layers are then integers too, since each output is an integer clamped.
The box of inputs is a box of fractions: it holds every integer input in it. Not modelled: a
runtime whose requantisation differs from this formula (for example one that rounds twice,
first the product by `M₀` to the high 32 bits, then the shift); its rule must be written as
this one, or the bound does not apply.

## Tags

neural network, quantisation, integer arithmetic, int8, fixed point, interval bound propagation

## Summary

- Contents: quantised networks in integer arithmetic: zero points, fixed-point multipliers,
  rounding rules, clamps
- Results: **every input in a box gives an output within the computed bounds**, and no
  accumulator overflows
-/

@[expose] public section

namespace Englib

namespace NeuralNet

open _root_.Englib.Float (qabs qabs_eq)

lemma rfloor_mono {s t : ℚ} (h : s ≤ t) : Rat.floor s ≤ Rat.floor t := Int.floor_mono h

lemma rfloor_nonneg {s : ℚ} (h : 0 ≤ s) : 0 ≤ Rat.floor s := Int.floor_nonneg.2 h

/-- **Every rounding is monotone**: `s ≤ t` gives `R s ≤ R t`. -/
theorem QRound.toInt_mono (R : QRound) {s t : ℚ} (h : s ≤ t) : R.toInt s ≤ R.toInt t := by
  cases R with
  | tiesToEven =>
    simp only [QRound.toInt]
    by_contra hc
    push Not at hc
    set a := Float.rne s
    set b := Float.rne t
    have h1 := Float.Binary.rne_nearest s b
    have h2 := Float.Binary.rne_nearest t a
    have hab : (b : ℚ) + 1 ≤ a := by exact_mod_cast hc
    -- `a` is nearest to `s` and `b` to `t`, with `b < a` and `s ≤ t`: then `s = t`
    have q1 := sq_le_sq.2 h1
    have q2 := sq_le_sq.2 h2
    have hs : s = t := by nlinarith
    subst hs
    exact absurd hc (lt_irrefl _)
  | tiesUp => exact rfloor_mono (by linarith)
  | tiesAway =>
    simp only [QRound.toInt]
    have f1 := rfloor_mono (show -t + 1 / 2 ≤ -s + 1 / 2 by linarith)
    have f2 := rfloor_mono (show s + 1 / 2 ≤ t + 1 / 2 by linarith)
    split_ifs with hs ht ht
    · omega
    · have : 0 ≤ Rat.floor (-s + 1 / 2) := rfloor_nonneg (by linarith)
      have : 0 ≤ Rat.floor (t + 1 / 2) := rfloor_nonneg (by push Not at ht; linarith)
      omega
    · exact absurd (lt_of_le_of_lt h ht) hs
    · exact f2
  | floor => exact rfloor_mono h
  | ceil =>
    simp only [QRound.toInt]
    have := rfloor_mono (show -t ≤ -s by linarith)
    omega
  | towardZero =>
    simp only [QRound.toInt]
    have f1 := rfloor_mono (show -t ≤ -s by linarith)
    have f2 := rfloor_mono h
    split_ifs with hs ht ht
    · omega
    · have : 0 ≤ Rat.floor (-s) := rfloor_nonneg (by linarith)
      have : 0 ≤ Rat.floor t := rfloor_nonneg (by push Not at ht; linarith)
      omega
    · exact absurd (lt_of_le_of_lt h ht) hs
    · exact f2

/-- The clamp is monotone. -/
lemma clamp_mono (lo hi : ℚ) {s t : ℚ} (h : s ≤ t) : clamp lo hi s ≤ clamp lo hi t :=
  max_le_max le_rfl (min_le_min le_rfl h)

/-- A box shifted by a zero point holds the shifted input. -/
lemma inBox_shift (z : ℚ) : ∀ {l u x : List ℚ}, InBox l u x →
    InBox (shift z l) (shift z u) (shift z x)
  | [], [], [], _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨h1, h2, h⟩ => ⟨by linarith, by linarith, inBox_shift z h⟩

/-- **One row**: every input in the box gives an output between `qLo` and `qHi`, if its
multiplier is at least 0. -/
theorem qOut_mem (R : QRound) (L : QLayer) {w l u x : List ℚ} {b m : ℚ} (hm : 0 ≤ m)
    (hx : InBox l u x) :
    qLo R L w b m l u ≤ qOut R L w b m x ∧ qOut R L w b m x ≤ qHi R L w b m l u := by
  obtain ⟨d1, d2⟩ := dot_mem w _ _ _ (inBox_shift L.zx hx)
  set lo := dotLo w (shift L.zx l) (shift L.zx u)
  set hi := dotHi w (shift L.zx l) (shift L.zx u)
  set d := dot w (shift L.zx x)
  have k1 := R.toInt_mono (mul_le_mul_of_nonneg_left (by linarith : b + lo ≤ b + d) hm)
  have k2 := R.toInt_mono (mul_le_mul_of_nonneg_left (by linarith : b + d ≤ b + hi) hm)
  have c1 : (R.toInt (m * (b + lo)) : ℚ) ≤ R.toInt (m * (b + d)) := by exact_mod_cast k1
  have c2 : (R.toInt (m * (b + d)) : ℚ) ≤ R.toInt (m * (b + hi)) := by exact_mod_cast k2
  exact ⟨clamp_mono _ _ (by linarith), clamp_mono _ _ (by linarith)⟩

/-- The rows of a layer. -/
lemma qRows_mem (R : QRound) (acc : ℚ) (L : QLayer) {l u x : List ℚ} (hx : InBox l u x) :
    ∀ (rs : List (List ℚ × ℚ)) (ms : List ℚ), rs.length = ms.length →
    (rs.zip ms).all (fun r => qRowOk acc L r.1.1 r.1.2 r.2 l u) = true →
    InBox (List.zipWith (fun (r : List ℚ × ℚ) m => qLo R L r.1 r.2 m l u) rs ms)
      (List.zipWith (fun (r : List ℚ × ℚ) m => qHi R L r.1 r.2 m l u) rs ms)
      (List.zipWith (fun (r : List ℚ × ℚ) m => qOut R L r.1 r.2 m x) rs ms)
  | [], [], _, _ => trivial
  | r :: rs, m :: ms, hlen, hok => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hok
    have hm : 0 ≤ m := by
      have := hok.1; simp only [qRowOk, Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1.1
    obtain ⟨c1, c2⟩ := qOut_mem R L (w := r.1) (b := r.2) hm hx
    exact ⟨c1, c2, qRows_mem R acc L hx rs ms (by simpa using hlen) hok.2⟩

/-- **A quantised layer maps the box into the propagated box.** -/
theorem qLayer_mem (R : QRound) (acc : ℚ) (L : QLayer) {l u x : List ℚ} (hx : InBox l u x)
    (hok : qLayerOk acc L l u = true) :
    InBox (qLayerLo R L l u) (qLayerHi R L l u) (qLayer R L x) := by
  simp only [qLayerOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hm, hb⟩, hall⟩ := hok
  exact qRows_mem R acc L hx (L.W.zip L.b) L.m (by simp [hm, hb]) hall

/-- **Every input in the box gives an output in the propagated box**, if every row met its
conditions. -/
theorem qEval_mem_qBounds (R : QRound) (acc : ℚ) : ∀ (net : List QLayer) {l u x : List ℚ},
    (qBounds R acc net l u).1 = true → InBox l u x →
    InBox (qBounds R acc net l u).2.1 (qBounds R acc net l u).2.2 (qEval R net x)
  | [], _, _, _, _, hx => hx
  | L :: Ls, _, _, _, hok, hx => by
    simp only [qBounds, Bool.and_eq_true] at hok ⊢
    exact qEval_mem_qBounds R acc Ls hok.2 (qLayer_mem R acc L hx hok.1)

/-- **Bounds by cells**: if every cell passes its checks and its propagated box lies inside
`[A, B]`, every input in the box `[l, u]` gives an output in `[A, B]`. -/
theorem qEval_mem_of_cells (R : QRound) (acc : ℚ) (net : List QLayer) {l u A B : List ℚ}
    {ks : List ℕ} (hlen : ks.length = l.length) (hk : ∀ k ∈ ks, 0 < k)
    (h : ∀ c ∈ cells l u ks, (qBounds R acc net c.1 c.2).1 = true ∧
      Within (qBounds R acc net c.1 c.2).2.1 (qBounds R acc net c.1 c.2).2.2 A B)
    {x : List ℚ} (hx : InBox l u x) : InBox A B (qEval R net x) := by
  obtain ⟨c, hc, hcx⟩ := exists_cell hlen hk hx
  exact InBox.mono (h c hc).2 (qEval_mem_qBounds R acc net (h c hc).1 hcx)

/-- The terms of the accumulator: their absolute values sum to at most `accAbs` less `|b|`. -/
lemma terms_le (z : ℚ) : ∀ (w l u x : List ℚ), InBox l u x →
    ((List.zipWith (· * ·) w (shift z x)).map abs).sum ≤
      ((w.zip (l.zip u)).map fun p =>
        max (qabs (p.1 * (p.2.1 - z))) (qabs (p.1 * (p.2.2 - z)))).sum
  | [], _, _, _, _ => by simp
  | _ :: _, [], [], [], _ => by simp [shift]
  | w :: ws, l :: ls, u :: us, x :: xs, ⟨hl, hu, h⟩ => by
    have ih := terms_le z ws ls us xs h
    simp only [shift, List.map_cons, List.zipWith_cons_cons, List.sum_cons,
      List.zip_cons_cons] at ih ⊢
    have key : |w * (x - z)| ≤ max (qabs (w * (l - z))) (qabs (w * (u - z))) := by
      rw [qabs_eq, qabs_eq]
      rcases le_total 0 w with hw | hw
      · exact abs_le_max_abs_abs (mul_le_mul_of_nonneg_left (by linarith) hw)
          (mul_le_mul_of_nonneg_left (by linarith) hw)
      · rw [max_comm]
        exact abs_le_max_abs_abs (mul_le_mul_of_nonpos_left (by linarith) hw)
          (mul_le_mul_of_nonpos_left (by linarith) hw)
    linarith

/-- **No accumulator overflows**: for every input in the box, the bias and the terms of a row's
accumulator have absolute values summing to at most `accAbs`, so every partial sum, in any
order, is at most `accAbs` in magnitude. -/
theorem acc_le (z : ℚ) (w : List ℚ) (b : ℚ) {l u x : List ℚ} (hx : InBox l u x) :
    |b| + ((List.zipWith (· * ·) w (shift z x)).map abs).sum ≤ accAbs z w b l u := by
  have := terms_le z w l u x hx
  simp only [accAbs, qabs_eq] at this ⊢
  linarith

end NeuralNet

end Englib
