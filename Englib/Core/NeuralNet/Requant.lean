/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Float
public import Englib.Core.NeuralNet.Requant.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Requantisation rules of integer networks, as named laws

A network in 8-bit integers sums products in a 32-bit accumulator and then multiplies the sum by a
real factor, rounds it to an integer, adds a zero point and clamps it to 8 bits. Runtimes round in
different ways, and two of them may give outputs that differ by one for the same network. A `Law`
is the rule of one runtime or standard, with its version; `Law.run` transcribes it, on unbounded
integers, and `Law.fits` says when the 32-bit integers of the runtime hold every number on the way.

**Sources** (read in December 2026):
- `onnx-qlinear-10`: ONNX operators `QLinearConv` (version 10) and `QLinearMatMul` ("rounding to
  nearest ties to even"), `docs/Operators.md` of ONNX 1.17.0. The specification does not say how
  the factor and the product are computed: the law takes them as exact.
- `onnxruntime-float32-1.20`: `MlasRequantizeOutput` in `onnxruntime/core/mlas/lib/quantize.cpp`
  of ONNX Runtime 1.20.0: the accumulator converted to `binary32`, times a `binary32` factor,
  rounded to nearest, ties to even. (It clamps before it rounds; as the limits are integers, this
  gives the same as clamping after.) Its factor is `X_scale * W_scale / Y_scale` in `binary32`
  (`qlinearconv.cc`): the certificate states the result.
- `litert-xnnpack-float32-2.18`: the `fp32` kernels of XNNPACK at the commit that TensorFlow 2.18.0
  fetches (`6b83f69d`, `tensorflow/workspace2.bzl`), such as
  `src/qs8-qc8w-gemm/gen/qs8-qc8w-gemm-1x2-minmax-fp32-scalar-lrintf.c`: the accumulator converted
  to `binary32`, times a `binary32` factor, clamped, and rounded by `lrintf` (to nearest, ties to
  even). It is what the default interpreter of LiteRT runs for 8-bit convolutions and dense layers.
- `litert-double-rounding-2.18`, `litert-single-rounding-2.18`: `MultiplyByQuantizedMultiplier`
  for 32-bit integers in `tensorflow/lite/kernels/internal/common.cc` of TensorFlow 2.18.0, with
  `SaturatingRoundingDoublingHighMul` and `RoundingDivideByPOT` of gemmlowp
  (`fixedpoint/fixedpoint.h`). The build flag `TFLITE_SINGLE_ROUNDING` chooses; LiteRT for
  Microcontrollers (`tensorflow/lite/micro/kernels/internal`, December 2026) turns it on by default.
- `cmsis-nn-double-rounding-7.0`, `cmsis-nn-single-rounding-7.0`: `arm_nn_requantize` in
  `Include/arm_nnsupportfunctions.h` of CMSIS-NN 7.0.0. The build flag
  `CMSIS_NN_USE_SINGLE_ROUNDING` chooses.
- `litert-average-2.18`: `AveragePool` in `reference/integer_ops/pooling.h` of TensorFlow 2.18.0;
  `arm_avgpool_s8.c` of CMSIS-NN 7.0.0 has the same formula.

The laws describe the reference (portable) code. Whether an optimised kernel of a device gives the
same bits is a claim of its vendor, not of this module. The laws were compared with runtimes on one
kind of processor (x86-64 with AVX2): `docs/kinds/quantized-graph-proof.md` says which, and where
they differ. That is a test, not a proof.

## Main definitions

* `Requant.Law`, `Requant.Law.run`: a law and what it computes.
* `Requant.Law.slope`, `Requant.Law.err`: the real factor it stands for, and a bound on its error.

## Main statements

* `Requant.Law.run_mono`: **every law is monotone**.
* `Requant.Law.near`: **every law is close to its real factor**, within `Law.err`.
* `Requant.cmsisDouble_eq`, `Requant.cmsisSingle_eq`: the rules of CMSIS-NN give the same integers
  as those of LiteRT, for every valid multiplier and shift.

## Implementation notes

`Law.err` is at most about one unit of the output: half a unit for one rounding, and half a unit
more, divided by the right shift, for the first of two roundings.

## References

* B. Jacob et al., "Quantization and Training of Neural Networks for Efficient
  Integer-Arithmetic-Only Inference", CVPR 2018, <https://arxiv.org/abs/1712.05877>
* gemmlowp: <https://github.com/google/gemmlowp>
* CMSIS-NN: <https://github.com/ARM-software/CMSIS-NN>
* ONNX operators: <https://github.com/onnx/onnx/blob/v1.17.0/docs/Operators.md>

## Tags

neural network, quantisation, requantisation, fixed point, int8, LiteRT, CMSIS-NN, ONNX

## Summary

- Contents: requantisation rules of integer networks as named, versioned laws: ONNX, ONNX Runtime,
  LiteRT (TensorFlow Lite) and CMSIS-NN
- Results: **every law is monotone and close to its real factor**; CMSIS-NN and LiteRT agree
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace Requant

open _root_.Englib.Float (rne rne_err)
open _root_.Englib.Float.Binary (binary32 rne_nearest)

/-! ### The steps -/

/-- **gemmlowp's high product rounds to nearest, ties up**: it is CMSIS-NN's. -/
theorem highMul_eq (a b : ℤ) : highMul a b = highMulNoSat a b := by
  unfold highMul highMulNoSat
  dsimp only
  generalize a * b = t
  split_ifs with h
  · rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; congr 1; ring
  · have e : t + (1 - 2 ^ 30) = -(2 ^ 30 - 1 - t) := by ring
    rw [e, Int.neg_tdiv, Int.tdiv_eq_ediv_of_nonneg (by omega)]
    omega

/-- The high product is within `2^30` of `a b`, in units of `2^31`. -/
lemma highMulNoSat_near (a b : ℤ) : |2 ^ 31 * highMulNoSat a b - a * b| ≤ 2 ^ 30 := by
  unfold highMulNoSat
  generalize a * b = t
  rw [abs_le]; constructor <;> omega

lemma highMulNoSat_mono {M : ℤ} (hM : 0 ≤ M) {a b : ℤ} (h : a ≤ b) :
    highMulNoSat a M ≤ highMulNoSat b M :=
  Int.ediv_le_ediv (by norm_num) (by have := mul_le_mul_of_nonneg_right h hM; omega)

/-- A quotient by a power of 2 is below 0 when the dividend is. -/
lemma ediv_pow_neg_iff (x : ℤ) (e : ℕ) : x / 2 ^ e < 0 ↔ x < 0 := by
  have hP : (0 : ℤ) < 2 ^ e := by positivity
  constructor
  · intro h
    by_contra hx
    exact absurd (Int.ediv_nonneg (not_lt.1 hx) hP.le) (not_le.2 h)
  · exact fun h => Int.ediv_neg_of_neg_of_pos h hP

/-- **The rounding divisions of gemmlowp and CMSIS-NN are the same.** -/
theorem divPowerOfTwo_eq (x : ℤ) (e : ℕ) : divPowerOfTwo x e = divPot x e := by
  unfold divPowerOfTwo divPot
  simp only [ediv_pow_neg_iff]
  split_ifs <;> simp

/-- The rounding division is to nearest: within half of `2^e`, and exact for `e = 0`. -/
lemma divPot_near (x : ℤ) (e : ℕ) : |2 ^ e * divPot x e - x| ≤ 2 ^ e / 2 := by
  have hP : (0 : ℤ) < 2 ^ e := by positivity
  have h1 := Int.mul_ediv_add_emod x (2 ^ e)
  have h2 := Int.emod_nonneg x hP.ne'
  have h3 := Int.emod_lt_of_pos x hP
  have hpar : (2 : ℤ) ^ e = 1 ∨ ∃ H : ℤ, (2 : ℤ) ^ e = 2 * H := by
    cases e with
    | zero => left; simp
    | succ n => right; exact ⟨2 ^ n, by ring⟩
  unfold divPot
  dsimp only
  generalize (2 : ℤ) ^ e = P at *
  generalize x / P = q at *
  generalize x % P = r at *
  have hm : P * (q + 1) = P * q + P := by ring
  rw [abs_le]
  split_ifs <;> simp only [add_zero, hm] <;> constructor <;>
    rcases hpar with h | ⟨H, h⟩ <;> omega

lemma divPot_mono (e : ℕ) {x y : ℤ} (h : x ≤ y) : divPot x e ≤ divPot y e := by
  have hP : (0 : ℤ) < 2 ^ e := by positivity
  have hq : x / 2 ^ e ≤ y / 2 ^ e := Int.ediv_le_ediv hP h
  have hx := Int.mul_ediv_add_emod x (2 ^ e)
  have hy := Int.mul_ediv_add_emod y (2 ^ e)
  have sx := ediv_pow_neg_iff x e
  have sy := ediv_pow_neg_iff y e
  unfold divPot
  dsimp only
  generalize (2 : ℤ) ^ e = P at *
  rcases hq.lt_or_eq with hlt | heq
  · split_ifs <;> omega
  · rw [heq] at hx sx ⊢
    split_ifs <;> omega

/-- `⌊(v + 2^k) / 2^(k + 1)⌋` rounds `v / 2^(k + 1)` to nearest. -/
lemma shiftRound_near (v : ℤ) (k : ℕ) :
    |2 ^ (k + 1) * ((v + 2 ^ k) / 2 ^ (k + 1)) - v| ≤ 2 ^ k := by
  have hP : (0 : ℤ) < 2 ^ (k + 1) := by positivity
  have h1 := Int.mul_ediv_add_emod (v + 2 ^ k) (2 ^ (k + 1))
  have h2 := Int.emod_nonneg (v + 2 ^ k) hP.ne'
  have h3 := Int.emod_lt_of_pos (v + 2 ^ k) hP
  have h4 : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by ring
  generalize (v + 2 ^ k) / 2 ^ (k + 1) = q at *
  generalize (v + 2 ^ k) % 2 ^ (k + 1) = r at *
  generalize (2 : ℤ) ^ (k + 1) = P at *
  rw [abs_le]; constructor <;> omega

/-- Shifting by all bits but one, adding 1 and shifting once more rounds as adding half first. -/
lemma shiftRound_eq (v : ℤ) (k : ℕ) : (v / 2 ^ k + 1) / 2 = (v + 2 ^ k) / 2 ^ (k + 1) := by
  have hP : (2 : ℤ) ^ k ≠ 0 := by positivity
  rw [pow_succ, ← Int.ediv_ediv_of_nonneg (by positivity), Int.add_ediv_of_dvd_right dvd_rfl,
    Int.ediv_self hP]

/-- The division of an average is to nearest. -/
lemma average_near {n : ℕ} (hn : 0 < n) (x : ℤ) :
    |(n : ℤ) * (if 0 < x then x + (n / 2 : ℕ) else x - (n / 2 : ℕ)).tdiv n - x| ≤
      ((n / 2 : ℕ) : ℤ) := by
  have hP : (0 : ℤ) < n := by exact_mod_cast hn
  have hh : (((n / 2 : ℕ) : ℤ)) = (n : ℤ) / 2 := by simp
  rw [hh]
  split_ifs with hx
  · rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
    have h1 := Int.mul_ediv_add_emod (x + (n : ℤ) / 2) n
    have h2 := Int.emod_nonneg (x + (n : ℤ) / 2) hP.ne'
    have h3 := Int.emod_lt_of_pos (x + (n : ℤ) / 2) hP
    rw [abs_le]; constructor <;> omega
  · rw [show x - (n : ℤ) / 2 = -(-x + (n : ℤ) / 2) by ring, Int.neg_tdiv,
      Int.tdiv_eq_ediv_of_nonneg (by omega)]
    have h1 := Int.mul_ediv_add_emod (-x + (n : ℤ) / 2) n
    have h2 := Int.emod_nonneg (-x + (n : ℤ) / 2) hP.ne'
    have h3 := Int.emod_lt_of_pos (-x + (n : ℤ) / 2) hP
    rw [mul_neg, abs_le]; constructor <;> omega

lemma average_mono {n : ℕ} (hn : 0 < n) {x y : ℤ} (h : x ≤ y) :
    (if 0 < x then x + (n / 2 : ℕ) else x - (n / 2 : ℕ)).tdiv n ≤
      (if 0 < y then y + (n / 2 : ℕ) else y - (n / 2 : ℕ)).tdiv n := by
  have hP : (0 : ℤ) < n := by exact_mod_cast hn
  exact Int.tdiv_le_tdiv hP (by split_ifs <;> omega)

/-- **Rounding to nearest is monotone**, for a map to a set of numbers `S` that no number of `S`
beats. -/
lemma nearest_mono {R : ℚ → ℚ} {S : ℚ → Prop} (hS : ∀ x, S (R x))
    (hR : ∀ x y, S y → |R x - x| ≤ |y - x|) {s t : ℚ} (h : s ≤ t) : R s ≤ R t := by
  by_contra hc
  push Not at hc
  have q1 := sq_le_sq.2 (hR s (R t) (hS t))
  have q2 := sq_le_sq.2 (hR t (R s) (hS s))
  have hs : s = t := by nlinarith
  subst hs
  exact absurd hc (lt_irrefl _)

lemma rne_mono {s t : ℚ} (h : s ≤ t) : rne s ≤ rne t := by
  have := nearest_mono (R := fun x => (rne x : ℚ)) (S := fun y => ∃ n : ℤ, (n : ℚ) = y)
    (fun x => ⟨rne x, rfl⟩) (by rintro x y ⟨n, rfl⟩; exact rne_nearest x n) h
  exact_mod_cast this

lemma round32_mono {s t : ℚ} (h : s ≤ t) : binary32.roundRaw s ≤ binary32.roundRaw t :=
  nearest_mono (fun x => binary32.isFloat_roundRaw (by decide) x)
    (fun x _ hy => binary32.roundRaw_nearest x hy) h

/-! ### The laws -/

/-- **On every valid multiplier and shift, the double rounding of CMSIS-NN gives the integers of
that of LiteRT.** -/
theorem cmsisDouble_eq (M s x : ℤ) :
    (Law.cmsisDouble7_0 M s).run x = (Law.litertDouble2_18 M s).run x := by
  simp only [Law.run, divPowerOfTwo_eq, highMul_eq]

lemma total_eq {s : ℤ} (h : s ≤ 30) : ∃ k : ℕ, total s = k + 1 :=
  ⟨total s - 1, by unfold total; omega⟩

/-- **The single rounding of CMSIS-NN gives the integers of that of LiteRT**, for a shift of at most
30. -/
theorem cmsisSingle_eq (M : ℤ) {s : ℤ} (hs : s ≤ 30) (x : ℤ) :
    (Law.cmsisSingle7_0 M s).run x = (Law.litertSingle2_18 M s).run x := by
  obtain ⟨k, h1⟩ := total_eq hs
  simp only [Law.run, h1, Nat.add_sub_cancel, shiftRound_eq]

/-- What `Law.valid` says of a fixed-point law. -/
lemma fixed_valid {M s : ℤ} (h : (decide (0 ≤ M) && decide (M ≤ int32Max) &&
    decide (-31 ≤ s) && decide (s ≤ 30)) = true) : 0 ≤ M ∧ s ≤ 30 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.2⟩

/-- **Every law is monotone**: a greater accumulator never gives a smaller result. -/
theorem Law.run_mono {L : Law} (hv : L.valid = true) {x y : ℤ} (h : x ≤ y) :
    L.run x ≤ L.run y := by
  have double : ∀ {M s : ℤ}, 0 ≤ M →
      (Law.litertDouble2_18 M s).run x ≤ (Law.litertDouble2_18 M s).run y := fun hM => by
    simp only [Law.run, highMul_eq]
    exact divPot_mono _ (highMulNoSat_mono hM (mul_le_mul_of_nonneg_right h (by positivity)))
  have single : ∀ {M s : ℤ}, 0 ≤ M →
      (Law.litertSingle2_18 M s).run x ≤ (Law.litertSingle2_18 M s).run y := fun hM => by
    simp only [Law.run]
    exact Int.ediv_le_ediv (by positivity) (by have := mul_le_mul_of_nonneg_right h hM; omega)
  have hq : (x : ℚ) ≤ y := by exact_mod_cast h
  cases L with
  | onnxQLinear10 m =>
    have hm : 0 ≤ m := by simpa [Law.valid] using hv
    exact rne_mono (mul_le_mul_of_nonneg_left hq hm)
  | ortFloat32v1_20 m | xnnpackFloat32v2_18 m =>
    have hm : 0 ≤ m := by
      simp only [Law.valid, Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.1.1
    exact rne_mono (round32_mono (mul_le_mul_of_nonneg_right (round32_mono hq) hm))
  | litertDouble2_18 M s => exact double (fixed_valid hv).1
  | cmsisDouble7_0 M s => rw [cmsisDouble_eq, cmsisDouble_eq]; exact double (fixed_valid hv).1
  | litertSingle2_18 M s => exact single (fixed_valid hv).1
  | cmsisSingle7_0 M s =>
    rw [cmsisSingle_eq M (fixed_valid hv).2, cmsisSingle_eq M (fixed_valid hv).2]
    exact single (fixed_valid hv).1
  | litertAverage2_18 n => exact average_mono (by simpa [Law.valid] using hv) h

/-- The denominator of the factor is above 0. -/
lemma Law.slope_pos {L : Law} (hv : L.valid = true) : 0 < L.slope.2 := by
  cases L <;> simp only [Law.slope]
  case onnxQLinear10 m => exact m.den_pos
  case ortFloat32v1_20 m => exact m.den_pos
  case xnnpackFloat32v2_18 m => exact m.den_pos
  case litertAverage2_18 n => simpa [Law.valid] using hv
  all_goals positivity

/-- An integer close to `m x` as a fraction, with the denominator cleared. -/
lemma clear_den {m E : ℚ} {x r : ℤ} (h : |(r : ℚ) - m * x| ≤ E) :
    |((m.den : ℤ) * r - m.num * x : ℤ)| ≤ ((m.den : ℚ) * E).floor := by
  have hd : (0 : ℚ) < m.den := by exact_mod_cast m.den_pos
  have hm : (m.den : ℚ) * m = m.num := Rat.den_mul_eq_num m
  change _ ≤ ⌊(m.den : ℚ) * E⌋
  rw [Int.le_floor]
  push_cast
  rw [show (m.den : ℚ) * r - m.num * x = m.den * (r - m * x) by rw [← hm]; ring, abs_mul,
    abs_of_pos hd]
  exact mul_le_mul_of_nonneg_left h hd.le

/-- **Every law is close to its real factor**: with `p / q` the factor (`Law.slope`), the result
for an accumulator `x` of magnitude at most `B` satisfies `|q · run x − p x| ≤ err B`. -/
theorem Law.near {L : Law} (hv : L.valid = true) {B x : ℤ} (hx : |x| ≤ B) :
    |(L.slope.2 : ℤ) * L.run x - L.slope.1 * x| ≤ L.err B := by
  have double : ∀ {M s : ℤ}, |((2 : ℤ) ^ (31 + right s)) * (Law.litertDouble2_18 M s).run x -
      M * 2 ^ left s * x| ≤ 2 ^ 31 * (2 ^ right s / 2) + 2 ^ 30 := fun {M s} => by
    simp only [Law.run, highMul_eq]
    have h1 := highMulNoSat_near (x * 2 ^ left s) M
    generalize highMulNoSat (x * 2 ^ left s) M = y at *
    have h2 := divPot_near y (right s)
    generalize divPot y (right s) = z at *
    rw [abs_le] at *
    have e1 : (2 : ℤ) ^ (31 + right s) * z = 2 ^ 31 * (2 ^ right s * z) := by rw [pow_add]; ring
    have e2 : M * 2 ^ left s * x = x * 2 ^ left s * M := by ring
    rw [e1, e2]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have single : ∀ {M s : ℤ}, s ≤ 30 → |((2 : ℤ) ^ total s) * (Law.litertSingle2_18 M s).run x -
      M * x| ≤ 2 ^ (total s - 1) := fun {M s} hs => by
    obtain ⟨k, h1⟩ := total_eq hs
    simp only [Law.run, h1, Nat.add_sub_cancel]
    rw [mul_comm M x]
    exact shiftRound_near _ _
  cases L with
  | onnxQLinear10 m =>
    refine (clear_den (E := 1 / 2) (rne_err _)).trans (le_of_eq ?_)
    change ⌊(m.den : ℚ) * (1 / 2)⌋ = ((m.den / 2 : ℕ) : ℤ)
    rw [show (m.den : ℚ) * (1 / 2) = ((m.den : ℕ) : ℚ) / ((2 : ℕ) : ℚ) by push_cast; ring,
      Rat.floor_natCast_div_natCast]
    simp
  | ortFloat32v1_20 m | xnnpackFloat32v2_18 m =>
    have hm : 0 ≤ m := by
      simp only [Law.valid, Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.1.1
    have hxB : |(x : ℚ)| ≤ B := by exact_mod_cast hx
    have hu : 0 ≤ binary32.u := by simp only [Float.Binary.u]; positivity
    have he : 0 ≤ binary32.eta := by simp only [Float.Binary.eta]; positivity
    refine clear_den ?_
    set y := binary32.roundRaw x with hy
    have h1 : |y - x| ≤ binary32.u * B + binary32.eta :=
      (binary32.roundRaw_err (by decide) x).trans (by nlinarith)
    set e₁ := binary32.u * B + binary32.eta
    have hyB : |y| ≤ B + e₁ := by
      have := abs_add_le (y - x) (x : ℚ); rw [sub_add_cancel] at this; linarith
    have h2 : |y * m| ≤ (B + e₁) * m := by
      rw [abs_mul, abs_of_nonneg hm]; exact mul_le_mul_of_nonneg_right hyB hm
    have h3 := (binary32.roundRaw_err (by decide) (y * m)).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left h2 hu) binary32.eta)
    have h4 := rne_err (binary32.roundRaw (y * m))
    have h5 : |y * m - m * x| ≤ e₁ * m := by
      rw [show y * m - m * x = (y - x) * m by ring, abs_mul, abs_of_nonneg hm]
      exact mul_le_mul_of_nonneg_right h1 hm
    simp only [Law.run, ← hy]
    rw [abs_le] at *
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
  | litertDouble2_18 M s =>
    simpa only [Law.slope, Law.err, Nat.cast_pow, Nat.cast_ofNat] using double
  | cmsisDouble7_0 M s =>
    rw [cmsisDouble_eq]
    simpa only [Law.slope, Law.err, Nat.cast_pow, Nat.cast_ofNat] using double
  | litertSingle2_18 M s =>
    simpa only [Law.slope, Law.err, Nat.cast_pow, Nat.cast_ofNat] using single (fixed_valid hv).2
  | cmsisSingle7_0 M s =>
    rw [cmsisSingle_eq M (fixed_valid hv).2]
    simpa only [Law.slope, Law.err, Nat.cast_pow, Nat.cast_ofNat] using single (fixed_valid hv).2
  | litertAverage2_18 n =>
    have := average_near (by simpa [Law.valid] using hv : 0 < n) x
    simpa only [Law.slope, Law.err, Law.run, one_mul] using this

end Requant

end NeuralNet

end Englib
