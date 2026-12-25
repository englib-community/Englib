/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.QuantGap.Defs
public import Englib.Core.NeuralNet.Quantized
public import Englib.Core.NeuralNet.FloatGap

/-!
# The gap between a quantised network and its reference network

A network deployed in integer arithmetic (`Englib.Core.NeuralNet.Quantized`) is made from a
reference network with rational weights, usually the float network before quantisation. A
property proved of the reference (by `relu-bounds` or `relu-proof`) carries over to the
quantised network only within the distance between the two at the same input. This module
bounds it: for every input `x` of a box, the quantised network run on the quantised input,
its output dequantised, `s_out (q_y − z_out)`, is within `g_k` of the reference output
`(eval net x)_k`, for each output `k`.

**The model.** The input `x` (any rational in the box) is quantised as
`q = clamp(lo, hi, z_in + R(x / s_in))` with the rounding `R` of the network (`quantIn`); the
quantised layers are those of `qEval`; each layer has the scale `s_y` of its output, so that the
dequantised value of an output `q_y` is `s_y (q_y − z_y)` (`deq`). The reference has ReLU
between its layers, the quantised network a clamp from the zero point up (a fused ReLU).

**The method.** Layer by layer, the reference values lie in an interval `[l, u]` (interval
propagation, as `bounds`) and the dequantised values within `e` of them. Row `i` of a layer, its
quantised weights `w`, bias `b`, multiplier `m`, its reference row `w_r`, `b_r`, has the
dequantised weights `ŵ_j = s_y m w_j / s_x` (`deqW`): the requantised value before rounding,
`s_y m (b + Σ w_j (q_j − z_x))`, is `s_y m b + Σ ŵ_j x̂_j`, `x̂` the dequantised input. Its
distance to the reference pre-activation `b_r + Σ w_rj x_j` is at most
`max |c + (ŵ − w_r) · x|` over the box (`c = s_y m b − b_r`, exact) plus `Σ |ŵ_j| e_j`
(`preGap`, `pre_near`). The rounding adds `s_y` times `R.err` (half a step to nearest, a step
for the directed roundings; `QRound.toInt_err`); a clamp is 1-Lipschitz, and adds the distance
by which the reference value may leave its range (`satOut`: saturation, `clamp_near`). After
ReLU, a row whose reference value stays below `−g` has no gap left (as in `relu-float-gap`).

## Main definitions

* `NeuralNet.QInput`, `NeuralNet.quantIn`: the quantisation of the input.
* `NeuralNet.QGLayer`, `NeuralNet.qgGaps`: a quantised layer with its output scale and its
  reference, and the propagated gaps.

## Main statements

* `NeuralNet.qgGaps_near`: **the dequantised outputs of the quantised network are within the
  propagated gaps of the reference outputs**, layer by layer.
* `NeuralNet.quant_near_of_cells`: **for every input of the box, the dequantised output of the
  quantised network run on the quantised input is within the claimed gaps of the reference
  output**, if every cell of a split of the box passes the check.
* `NeuralNet.accFits_of`: no accumulator leaves its range.

## Implementation notes

The inputs are rationals (every input a runtime reads, a float or an integer, is one); nothing
is proved for an irrational input, where the rounding of the input is not continuous. The
quantised network is that of `qEval`, exact;
whether a runtime follows it is the question of `quantized-net-bounds`. The gaps are absolute,
componentwise, and grow with the depth (each layer multiplies them by about `Σ |ŵ_j|`).

## Tags

neural network, quantisation, int8, integer arithmetic, reference network, forward error

## Summary

- Contents: the distance between a quantised network in integer arithmetic and its reference
  network, at the same input, with the quantisation of the input
- Results: **every input in a box gives, through the quantised network, dequantised outputs
  within the propagated gaps of the reference outputs**
-/

@[expose] public section

namespace Englib

namespace NeuralNet

open _root_.Englib.Float (qabs qabs_eq upQ le_upQ)

/-- **The error of a rounding to an integer**: `|R s − s| ≤ R.err`, `1/2` to nearest and `1`
for the directed roundings. -/
theorem QRound.toInt_err (R : QRound) (s : ℚ) : |(R.toInt s : ℚ) - s| ≤ R.err := by
  have hf : ∀ t : ℚ, (Rat.floor t : ℚ) ≤ t := fun t => Int.floor_le t
  have hf' : ∀ t : ℚ, t < (Rat.floor t : ℚ) + 1 := fun t => Int.lt_floor_add_one t
  cases R with
  | tiesToEven =>
    simp only [QRound.toInt, QRound.err]
    have h1 := Float.Binary.rne_nearest s (Rat.floor s)
    have h2 := Float.Binary.rne_nearest s (Rat.floor s + 1)
    have a := hf s
    have b := hf' s
    push_cast at h2
    rcases le_total (s - Rat.floor s) (1 / 2) with h | h
    · have k : |(Rat.floor s : ℚ) - s| = s - Rat.floor s := by
        rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
      rw [k] at h1
      linarith
    · have k : |(Rat.floor s : ℚ) + 1 - s| = Rat.floor s + 1 - s := abs_of_nonneg (by linarith)
      rw [k] at h2
      linarith
  | tiesUp =>
    simp only [QRound.toInt, QRound.err]
    have a := hf (s + 1 / 2)
    have b := hf' (s + 1 / 2)
    rw [abs_le]; constructor <;> linarith
  | tiesAway =>
    simp only [QRound.toInt, QRound.err]
    have a := hf (s + 1 / 2)
    have b := hf' (s + 1 / 2)
    have c := hf (-s + 1 / 2)
    have d := hf' (-s + 1 / 2)
    split_ifs <;> (push_cast; rw [abs_le]; constructor <;> linarith)
  | floor =>
    simp only [QRound.toInt, QRound.err]
    have a := hf s
    have b := hf' s
    rw [abs_le]; constructor <;> linarith
  | ceil =>
    simp only [QRound.toInt, QRound.err]
    have a := hf (-s)
    have b := hf' (-s)
    push_cast
    rw [abs_le]; constructor <;> linarith
  | towardZero =>
    simp only [QRound.toInt, QRound.err]
    have a := hf s
    have b := hf' s
    have c := hf (-s)
    have d := hf' (-s)
    split_ifs <;> (push_cast; rw [abs_le]; constructor <;> linarith)

/-- `R.err` is at least `0`. -/
lemma QRound.err_nonneg (R : QRound) : 0 ≤ R.err := by
  cases R <;> norm_num [QRound.err]

/-- **A clamp is 1-Lipschitz, and saturates**: `|clamp lo hi a − w| ≤ |a − w| + S` when `S`
bounds the distance from `w` to `[lo, hi]`. -/
lemma clamp_near {lo hi a w S : ℚ} (h0 : 0 ≤ S) (h1 : lo - w ≤ S) (h2 : w - hi ≤ S) :
    |clamp lo hi a - w| ≤ |a - w| + S := by
  have k1 := le_abs_self (a - w)
  have k2 := neg_abs_le (a - w)
  rw [abs_le]
  unfold clamp
  constructor <;> (simp only [max_def, min_def]; split_ifs <;> linarith)

/-- The top of a clamp: `|min hi a − w| ≤ |a − w| + S` when `w − hi ≤ S`, `0 ≤ S`. -/
lemma min_near {hi a w S : ℚ} (h0 : 0 ≤ S) (h2 : w - hi ≤ S) :
    |min hi a - w| ≤ |a - w| + S := by
  have k1 := le_abs_self (a - w)
  have k2 := neg_abs_le (a - w)
  rw [abs_le]
  constructor <;> (simp only [min_def]; split_ifs <;> linarith)

/-- The saturation bounds the distance outside `[lo, hi]` of every `w` in `[wl, wu]`. -/
lemma satOut_le {lo hi wl wu w : ℚ} (hl : wl ≤ w) (hu : w ≤ wu) :
    0 ≤ satOut lo hi wl wu ∧ lo - w ≤ satOut lo hi wl wu ∧ w - hi ≤ satOut lo hi wl wu := by
  unfold satOut
  refine ⟨le_max_left _ _, ?_, ?_⟩
  · exact le_trans (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
  · exact le_trans (by linarith) ((le_max_right _ _).trans (le_max_right _ _))

/-- Division by a positive scale is monotone. -/
lemma div_mono_of_pos {s a b : ℚ} (hs : 0 < s) (h : a ≤ b) : a / s ≤ b / s :=
  div_le_div_of_nonneg_right h hs.le

/-- One input, quantised and dequantised: within `s (R.err + saturation)` of itself. -/
lemma quant_one (R : QRound) (I : QInput) (hs : 0 < I.s) {a b v : ℚ} (ha : a ≤ v)
    (hb : v ≤ b) :
    I.s * (clamp I.lo I.hi (I.z + (R.toInt (v / I.s) : ℚ)) - I.z) - v ≤
        upQ (I.s * (R.err + satOut I.lo I.hi (I.z + a / I.s) (I.z + b / I.s))) ∧
      v - I.s * (clamp I.lo I.hi (I.z + (R.toInt (v / I.s) : ℚ)) - I.z) ≤
        upQ (I.s * (R.err + satOut I.lo I.hi (I.z + a / I.s) (I.z + b / I.s))) := by
  set w := I.z + v / I.s
  set c := clamp I.lo I.hi (I.z + (R.toInt (v / I.s) : ℚ))
  set S := satOut I.lo I.hi (I.z + a / I.s) (I.z + b / I.s)
  obtain ⟨s0, s1, s2⟩ := satOut_le (lo := I.lo) (hi := I.hi)
    (show I.z + a / I.s ≤ w from by simp only [w]; linarith [div_mono_of_pos hs ha])
    (show w ≤ I.z + b / I.s from by simp only [w]; linarith [div_mono_of_pos hs hb])
  have hc := clamp_near (a := I.z + (R.toInt (v / I.s) : ℚ)) s0 s1 s2
  have e1 : I.z + (R.toInt (v / I.s) : ℚ) - w = (R.toInt (v / I.s) : ℚ) - v / I.s := by
    simp only [w]; ring
  rw [e1] at hc
  have hk := abs_le.1 (hc.trans (add_le_add_left (R.toInt_err (v / I.s)) _))
  have q : I.s * (c - I.z) - v = I.s * (c - w) := by simp only [w]; field_simp; ring
  have up := le_upQ (I.s * (R.err + S))
  have m1 := mul_le_mul_of_nonneg_left hk.2 hs.le
  have m2 := mul_le_mul_of_nonneg_left hk.1 hs.le
  constructor
  · rw [q]; linarith
  · have : v - I.s * (c - I.z) = -(I.s * (c - w)) := by rw [← q]; ring
    rw [this]; linarith

/-- **The quantised input**: every input `x` of the box `[l, u]`, quantised, dequantises to
within `inGap` of `x`. -/
theorem quantIn_near (R : QRound) (I : QInput) (hI : qInputOk I = true) :
    ∀ {l u x : List ℚ}, InBox l u x → Near (deq I.s I.z (quantIn R I x)) x (inGap R I l u)
  | [], [], [], _ => trivial
  | a :: l, b :: u, v :: x, ⟨ha, hb, h⟩ => by
    have hs : 0 < I.s := by
      simp only [qInputOk, Bool.and_eq_true, decide_eq_true_eq] at hI; exact hI.1
    obtain ⟨c1, c2⟩ := quant_one R I hs ha hb
    exact ⟨c1, c2, quantIn_near R I hI h⟩

/-- The dequantised weights against the dequantised input: `ŵ · x̂ = s_y m (w · (q − z_x))`. -/
lemma dot_deqW {sx : ℚ} (hsx : sx ≠ 0) (sy m zx : ℚ) : ∀ (w q : List ℚ),
    dot (deqW sx sy m w) (deq sx zx q) = sy * m * dot w (shift zx q)
  | [], _ => by simp [dot, deqW]
  | _ :: _, [] => by simp [dot, deqW, deq, shift]
  | a :: w, v :: q => by
    have ih := dot_deqW hsx sy m zx w q
    have hd : ∀ c cs d ds, dot (c :: cs) (d :: ds) = c * d + dot cs ds := fun _ _ _ _ => by
      simp [dot]
    simp only [deqW, deq, shift, List.map_cons] at ih ⊢
    rw [hd, hd, ih]
    field_simp

/-- A dot product of a difference of rows of the same length. -/
lemma dot_subL : ∀ (a b x : List ℚ), a.length = b.length → dot (subL a b) x = dot a x - dot b x
  | [], [], _, _ => by simp [dot, subL]
  | _ :: _, _ :: _, [], _ => by simp [dot, subL]
  | a :: as, b :: bs, v :: x, h => by
    have ih := dot_subL as bs x (by simpa using h)
    have hd : ∀ c cs d ds, dot (c :: cs) (d :: ds) = c * d + dot cs ds := fun _ _ _ _ => by
      simp [dot]
    simp only [subL, List.zipWith_cons_cons] at ih ⊢
    rw [hd, hd, hd, ih]
    ring

/-- **A row before rounding**: the requantised value of a quantised row, in the units of the
reference, is within `preGap` of the reference pre-activation. -/
theorem pre_near {sx sy m zx bq br : ℚ} {wq wr l u e x q : List ℚ} (hsx : 0 < sx)
    (hlen : wq.length = wr.length) (hx : InBox l u x) (hn : Near (deq sx zx q) x e) :
    |sy * (m * (bq + dot wq (shift zx q))) - (dot wr x + br)| ≤
      preGap sx sy m wq bq wr br l u e := by
  set wh := deqW sx sy m wq
  have h1 := dot_deqW hsx.ne' sy m zx wq q
  have hl : wh.length = wr.length := by simp [wh, deqW, hlen]
  have h2 := dot_subL wh wr x hl
  obtain ⟨d1, d2⟩ := dot_mem (subL wh wr) l u x hx
  have h3 := dot_sub_le wh (deq sx zx q) x e hn
  have q1 : sy * (m * (bq + dot wq (shift zx q))) - (dot wr x + br) =
      ((sy * m * bq - br) + dot (subL wh wr) x) + (dot wh (deq sx zx q) - dot wh x) := by
    rw [h2, h1]; ring
  have h4 := abs_le_max_abs_abs (show (sy * m * bq - br) + dotLo (subL wh wr) l u ≤
    (sy * m * bq - br) + dot (subL wh wr) x by linarith)
    (show (sy * m * bq - br) + dot (subL wh wr) x ≤
      (sy * m * bq - br) + dotHi (subL wh wr) l u by linarith)
  unfold preGap
  simp only [qabs_eq]
  rw [q1]
  exact (abs_add_le _ _).trans (add_le_add h4 h3)

/-- The rounding, in steps of `sy`: `|R t − z / sy| ≤ R.err + D / sy` when `|sy t − z| ≤ D`. -/
lemma round_near (R : QRound) {sy t z D : ℚ} (hsy : 0 < sy) (h : |sy * t - z| ≤ D) :
    |(R.toInt t : ℚ) - z / sy| ≤ R.err + D / sy := by
  have q : (R.toInt t : ℚ) - z / sy = ((R.toInt t : ℚ) - t) + (sy * t - z) / sy := by
    field_simp; ring
  rw [q]
  refine (abs_add_le _ _).trans (add_le_add (R.toInt_err t) ?_)
  rw [abs_div, abs_of_pos hsy]
  exact div_mono_of_pos hsy h

/-- **A row of the last layer**: its dequantised output is within `lastRowGap` of the reference
value. -/
theorem lastRow_near (R : QRound) {sx : ℚ} (G : QGLayer) {wq wr l u e x q : List ℚ}
    {bq m br : ℚ} (hsx : 0 < sx) (hsy : 0 < G.sy) (hlen : wq.length = wr.length)
    (hx : InBox l u x) (hn : Near (deq sx G.Q.zx q) x e) :
    G.sy * (qOut R G.Q wq bq m q - G.Q.zy) - (dot wr x + br) ≤
        lastRowGap R sx G wq bq m wr br l u e ∧
      dot wr x + br - G.sy * (qOut R G.Q wq bq m q - G.Q.zy) ≤
        lastRowGap R sx G wq bq m wr br l u e := by
  set sy := G.sy
  set z := dot wr x + br
  set t := m * (bq + dot wq (shift G.Q.zx q))
  set D := preGap sx sy m wq bq wr br l u e
  have hp := pre_near (sy := sy) (m := m) (bq := bq) (br := br) hsx hlen hx hn
  have hr := round_near R hsy hp
  obtain ⟨d1, d2⟩ := dot_mem wr l u x hx
  set w := G.Q.zy + z / sy
  obtain ⟨s0, s1, s2⟩ := satOut_le (lo := G.Q.lo) (hi := G.Q.hi)
    (show G.Q.zy + (dotLo wr l u + br) / sy ≤ w from by
      linarith [div_mono_of_pos hsy (show dotLo wr l u + br ≤ z by linarith)])
    (show w ≤ G.Q.zy + (dotHi wr l u + br) / sy from by
      linarith [div_mono_of_pos hsy (show z ≤ dotHi wr l u + br by linarith)])
  have hc := clamp_near (a := G.Q.zy + (R.toInt t : ℚ)) s0 s1 s2
  have e1 : G.Q.zy + (R.toInt t : ℚ) - w = (R.toInt t : ℚ) - z / sy := by simp only [w]; ring
  rw [e1] at hc
  have hk := abs_le.1 (hc.trans (add_le_add_left hr _))
  have q1 : sy * (qOut R G.Q wq bq m q - G.Q.zy) - z =
      sy * (clamp G.Q.lo G.Q.hi (G.Q.zy + (R.toInt t : ℚ)) - w) := by
    simp only [qOut, w, t]; field_simp; ring
  have up := le_upQ (sy * R.err + D +
    sy * satOut G.Q.lo G.Q.hi (G.Q.zy + (dotLo wr l u + br) / sy)
      (G.Q.zy + (dotHi wr l u + br) / sy))
  have m1 := mul_le_mul_of_nonneg_left hk.2 hsy.le
  have m2 := mul_le_mul_of_nonneg_left hk.1 hsy.le
  have ed : sy * (D / sy) = D := by field_simp
  unfold lastRowGap
  constructor
  · rw [q1]; nlinarith
  · have : z - sy * (qOut R G.Q wq bq m q - G.Q.zy) =
        -(sy * (clamp G.Q.lo G.Q.hi (G.Q.zy + (R.toInt t : ℚ)) - w)) := by rw [← q1]; ring
    rw [this]; nlinarith

/-- **A row of a hidden layer**: with the clamp starting at the zero point, its dequantised
output is within `hidRowGap` of the reference value after ReLU. -/
theorem hidRow_near (R : QRound) {sx : ℚ} (G : QGLayer) {wq wr l u e x q : List ℚ}
    {bq m br : ℚ} (hsx : 0 < sx) (hsy : 0 < G.sy) (hlo : G.Q.lo = G.Q.zy)
    (hlen : wq.length = wr.length) (hx : InBox l u x) (hn : Near (deq sx G.Q.zx q) x e) :
    G.sy * (qOut R G.Q wq bq m q - G.Q.zy) - max 0 (dot wr x + br) ≤
        hidRowGap R sx G wq bq m wr br l u e ∧
      max 0 (dot wr x + br) - G.sy * (qOut R G.Q wq bq m q - G.Q.zy) ≤
        hidRowGap R sx G wq bq m wr br l u e := by
  set sy := G.sy
  set z := dot wr x + br
  set t := m * (bq + dot wq (shift G.Q.zx q))
  set D := preGap sx sy m wq bq wr br l u e
  have hp := pre_near (sy := sy) (m := m) (bq := bq) (br := br) hsx hlen hx hn
  have hr := round_near R hsy hp
  obtain ⟨_, d2⟩ := dot_mem wr l u x hx
  set zh := dotHi wr l u + br
  set w := G.Q.zy + z / sy
  have hz : z / sy ≤ zh / sy := div_mono_of_pos hsy (by simp only [z, zh]; linarith)
  have s0 : (0 : ℚ) ≤ max 0 (G.Q.zy + zh / sy - G.Q.hi) := le_max_left _ _
  have s2 : w - G.Q.hi ≤ max 0 (G.Q.zy + zh / sy - G.Q.hi) :=
    le_trans (by simp only [w]; linarith) (le_max_right _ _)
  have hc := min_near (a := G.Q.zy + (R.toInt t : ℚ)) s0 s2
  have e1 : G.Q.zy + (R.toInt t : ℚ) - w = (R.toInt t : ℚ) - z / sy := by simp only [w]; ring
  rw [e1] at hc
  set g := R.err + D / sy + max 0 (G.Q.zy + zh / sy - G.Q.hi)
  have hk := abs_le.1 (show |min G.Q.hi (G.Q.zy + (R.toInt t : ℚ)) - w| ≤ g by
    simp only [g]; linarith)
  set p := min G.Q.hi (G.Q.zy + (R.toInt t : ℚ)) - G.Q.zy
  obtain ⟨c1, c2⟩ := relu_gap_le (a := p) (g := g) hz (by simp only [p, w] at hk ⊢; linarith)
    (by simp only [p, w] at hk ⊢; linarith)
  have hq : qOut R G.Q wq bq m q - G.Q.zy = max 0 p := by
    simp only [qOut, clamp, hlo, p, t]
    simp only [max_def]; split_ifs <;> linarith
  have hy : max 0 z = sy * max 0 (z / sy) := by
    rw [mul_max_of_nonneg _ _ hsy.le, mul_zero]; congr 1; field_simp
  have up := le_upQ (sy * min g (max 0 (zh / sy + g)))
  unfold hidRowGap
  rw [hq, hy]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left c1 hsy.le]
  · nlinarith [mul_le_mul_of_nonneg_left c2 hsy.le]

/-- **The rows of a layer**: a bound per pair of rows gives `Near` over the layer. -/
lemma rows_near_of (F : List ℚ → ℚ → ℚ → ℚ) (Z : List ℚ → ℚ → ℚ)
    (g : List ℚ → ℚ → ℚ → List ℚ → ℚ → ℚ)
    (h : ∀ wq bq m wr br, wq.length = wr.length →
      F wq bq m - Z wr br ≤ g wq bq m wr br ∧ Z wr br - F wq bq m ≤ g wq bq m wr br) :
    ∀ (WQ : List (List ℚ)) (BQ M : List ℚ) (WR : List (List ℚ)) (BR : List ℚ),
    rowsMatch WQ BQ M WR BR = true →
    Near (List.zipWith (fun (r : List ℚ × ℚ) m => F r.1 r.2 m) (WQ.zip BQ) M)
      (List.zipWith Z WR BR) (rowsGap g WQ BQ M WR BR)
  | [], [], [], [], [], _ => trivial
  | wq :: WQ, bq :: BQ, m :: M, wr :: WR, br :: BR, hm => by
    simp only [rowsMatch, Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨c1, c2⟩ := h wq bq m wr br hm.1
    exact ⟨c1, c2, rows_near_of F Z g h WQ BQ M WR BR hm.2⟩
  | [], [], [], [], _ :: _, hm | [], [], [], _ :: _, _, hm | [], [], _ :: _, _, _, hm
  | [], _ :: _, _, _, _, hm | _ :: _, [], _, _, _, hm | _ :: _, _ :: _, [], _, _, hm
  | _ :: _, _ :: _, _ :: _, [], _, hm | _ :: _, _ :: _, _ :: _, _ :: _, [], hm => by
    simp [rowsMatch] at hm

/-- **The last layer**: its dequantised outputs are within the gaps of the reference outputs. -/
theorem lastLayer_near (R : QRound) {sx zp : ℚ} (G : QGLayer) {l u e x q : List ℚ}
    (hok : qgLayerOk sx zp G true = true) (hx : InBox l u x) (hn : Near (deq sx zp q) x e) :
    Near (deq G.sy G.Q.zy (qLayer R G.Q q)) (affine G.ref x)
      (rowsGap (fun wq bq m wr br => lastRowGap R sx G wq bq m wr br l u e)
        G.Q.W G.Q.b G.Q.m G.ref.W G.ref.b) := by
  simp only [qgLayerOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hsx, hsy⟩, hz⟩, hm⟩, _⟩, _⟩ := hok
  rw [← hz] at hn
  have := rows_near_of (fun wq bq m => G.sy * (qOut R G.Q wq bq m q - G.Q.zy))
    (fun wr br => dot wr x + br) _ (fun wq bq m wr br hl => lastRow_near R G hsx hsy hl hx hn)
    _ _ _ _ _ hm
  simpa only [deq, qLayer, List.map_zipWith, affine] using this

/-- **A hidden layer**: its dequantised outputs are within the gaps of the reference outputs
after ReLU. -/
theorem hidLayer_near (R : QRound) {sx zp : ℚ} (G : QGLayer) {l u e x q : List ℚ}
    (hok : qgLayerOk sx zp G false = true) (hx : InBox l u x) (hn : Near (deq sx zp q) x e) :
    Near (deq G.sy G.Q.zy (qLayer R G.Q q)) (relu (affine G.ref x))
      (rowsGap (fun wq bq m wr br => hidRowGap R sx G wq bq m wr br l u e)
        G.Q.W G.Q.b G.Q.m G.ref.W G.ref.b) := by
  simp only [qgLayerOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.false_or]
    at hok
  obtain ⟨⟨⟨⟨⟨hsx, hsy⟩, hz⟩, hm⟩, _⟩, hlo⟩ := hok
  rw [← hz] at hn
  have := rows_near_of (fun wq bq m => G.sy * (qOut R G.Q wq bq m q - G.Q.zy))
    (fun wr br => max 0 (dot wr x + br)) _
    (fun wq bq m wr br hl => hidRow_near R G hsx hsy hlo hl hx hn) _ _ _ _ _ hm
  simpa only [deq, qLayer, List.map_zipWith, affine, relu] using this

/-- **The dequantised outputs of the quantised network are within the propagated gaps of the
reference outputs**: if the reference input `x` lies in `[l, u]`, the quantised input `q`,
dequantised with the scale `sx` and zero point `zp`, is within `e` of `x`, and every layer met
its conditions, then the output of the quantised network (`qEval`), dequantised with the scale
and zero point of its last layer, is within `(qgGaps R net sx zp l u e).2` of `eval`. -/
theorem qgGaps_near (R : QRound) : ∀ (net : List QGLayer) {sx zp : ℚ} {l u e x q : List ℚ},
    (qgGaps R net sx zp l u e).1 = true → InBox l u x → Near (deq sx zp q) x e →
    Near (deq (qgOut net sx zp).1 (qgOut net sx zp).2 (qEval R (net.map (·.Q)) q))
      (eval (net.map (·.ref)) x) (qgGaps R net sx zp l u e).2
  | [], _, _, _, _, _, _, _, _, _, hn => by simpa [qgOut, qEval, eval, qgGaps] using hn
  | [G], _, _, _, _, _, _, _, hok, hx, hn => by
    simp only [qgGaps] at hok ⊢
    simpa [qgOut, qEval, eval] using lastLayer_near R G hok hx hn
  | G :: G' :: Gs, _, _, _, _, _, _, _, hok, hx, hn => by
    simp only [qgGaps, Bool.and_eq_true] at hok ⊢
    have ih := qgGaps_near R (G' :: Gs) hok.2 (relu_mem (affine_mem G.ref hx))
      (hidLayer_near R G hok.1 hx hn)
    simpa [qgOut, qEval, eval] using ih

/-- **Gaps by cells**: if on every cell of the split box the check passes (`qgCellOk`), every
input `x` of the box, quantised (`quantIn`) and run through the quantised network (`qEval`),
gives outputs that, dequantised with the scale and zero point of the last layer, are within
`G` of the reference outputs at `x`. -/
theorem quant_near_of_cells (R : QRound) (I : QInput) (net : List QGLayer) {l u G : List ℚ}
    {ks : List ℕ} (hlen : ks.length = l.length) (hk : ∀ k ∈ ks, 0 < k)
    (h : ∀ c ∈ cells l u ks, qgCellOk R I net c.1 c.2 G = true) {x : List ℚ}
    (hx : InBox l u x) :
    Near (deq (qgOut net I.s I.z).1 (qgOut net I.s I.z).2
      (qEval R (net.map (·.Q)) (quantIn R I x))) (eval (net.map (·.ref)) x) G := by
  obtain ⟨c, hc, hcx⟩ := exists_cell hlen hk hx
  have hok := h c hc
  simp only [qgCellOk, Bool.and_eq_true] at hok
  exact (qgGaps_near R net hok.1.2 hcx (quantIn_near R I hok.1.1 hcx)).mono hok.2

/-! ### Accumulators -/

/-- The accumulators of the quantised network at the input `x` fit `[−acc, acc]`: for each
layer, each row `w`, `b` has `|b| + Σ |w_j (x_j − zx)| ≤ acc` (so every partial sum, in any
order, fits), at the layer's own input. -/
def AccFits (R : QRound) (acc : ℚ) : List QLayer → List ℚ → Prop
  | [], _ => True
  | L :: Ls, x => (∀ r ∈ L.W.zip L.b,
      |r.2| + ((List.zipWith (· * ·) r.1 (shift L.zx x)).map abs).sum ≤ acc) ∧
      AccFits R acc Ls (qLayer R L x)

/-- The terms of an accumulator over inputs in `[lo, hi]`. -/
lemma rangeTerms_le (zx lo hi : ℚ) : ∀ (w x : List ℚ), (∀ v ∈ x, lo ≤ v ∧ v ≤ hi) →
    ((List.zipWith (· * ·) w (shift zx x)).map abs).sum ≤
      (w.map fun v => max (qabs (v * (lo - zx))) (qabs (v * (hi - zx)))).sum
  | [], _, _ => by simp
  | w :: ws, [], _ => by
    simp only [shift, List.map_nil, List.zipWith_nil_right, List.sum_nil]
    exact List.sum_nonneg (by
      intro a ha
      simp only [List.mem_map] at ha
      obtain ⟨b, _, rfl⟩ := ha
      exact (abs_nonneg _).trans (by rw [← qabs_eq]; exact le_max_left _ _))
  | w :: ws, v :: x, h => by
    have ih := rangeTerms_le zx lo hi ws x (fun a ha => h a (List.mem_cons_of_mem _ ha))
    obtain ⟨h1, h2⟩ := h v List.mem_cons_self
    simp only [shift, List.map_cons, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
    have key : |w * (v - zx)| ≤ max (qabs (w * (lo - zx))) (qabs (w * (hi - zx))) := by
      rw [qabs_eq, qabs_eq]
      rcases le_total 0 w with hw | hw
      · exact abs_le_max_abs_abs (mul_le_mul_of_nonneg_left (by linarith) hw)
          (mul_le_mul_of_nonneg_left (by linarith) hw)
      · rw [max_comm]
        exact abs_le_max_abs_abs (mul_le_mul_of_nonpos_left (by linarith) hw)
          (mul_le_mul_of_nonpos_left (by linarith) hw)
    linarith

/-- The outputs of a clamp lie in its range. -/
lemma clamp_mem {lo hi : ℚ} (h : lo ≤ hi) (a : ℚ) : lo ≤ clamp lo hi a ∧ clamp lo hi a ≤ hi :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

/-- The outputs of a quantised layer lie in the range of its clamp. -/
lemma qLayer_range (R : QRound) (L : QLayer) (h : L.lo ≤ L.hi) (x : List ℚ) :
    ∀ v ∈ qLayer R L x, L.lo ≤ v ∧ v ≤ L.hi := by
  intro v hv
  simp only [qLayer, List.mem_iff_getElem, List.getElem_zipWith] at hv
  obtain ⟨i, _, rfl⟩ := hv
  exact clamp_mem h _

/-- The quantised input lies in the range of the input type. -/
lemma quantIn_range (R : QRound) (I : QInput) (hI : qInputOk I = true) (x : List ℚ) :
    ∀ v ∈ quantIn R I x, I.lo ≤ v ∧ v ≤ I.hi := by
  simp only [qInputOk, Bool.and_eq_true, decide_eq_true_eq] at hI
  intro v hv
  simp only [quantIn, List.mem_map] at hv
  obtain ⟨a, _, rfl⟩ := hv
  exact clamp_mem hI.2 _

/-- **No accumulator overflows**: if `accOk` passes from the range `[lo, hi]`, every input with
entries in `[lo, hi]` gives accumulators within `[−acc, acc]` in every layer. -/
theorem accFits_of (R : QRound) (acc : ℚ) : ∀ (net : List QLayer) {lo hi : ℚ} {x : List ℚ},
    accOk acc lo hi net = true → (∀ v ∈ x, lo ≤ v ∧ v ≤ hi) → AccFits R acc net x
  | [], _, _, _, _, _ => trivial
  | L :: Ls, _, _, x, hok, hx => by
    simp only [accOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
    refine ⟨fun r hr => ?_, accFits_of R acc Ls hok.2 (qLayer_range R L hok.1.2 x)⟩
    have := rangeTerms_le L.zx _ _ r.1 x hx
    have hb := hok.1.1 r hr
    simp only [rangeAcc] at hb
    linarith [qabs_eq r.2]

end NeuralNet

end Englib
