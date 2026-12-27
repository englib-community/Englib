/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Float.Defs

/-!
# Requantisation rules of integer networks, as named laws: definitions

The definitions of `Englib.Core.NeuralNet.Requant` (see there for what they mean and for their
sources), without its theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace Requant

/-! ### Steps of the fixed-point rules -/

/-- The least number of a 32-bit signed integer. -/
def int32Min : Int := -2 ^ 31

/-- The greatest number of a 32-bit signed integer. -/
def int32Max : Int := 2 ^ 31 - 1

/-- Whether an integer is a 32-bit signed integer. -/
def isInt32 (x : Int) : Bool := decide (int32Min ≤ x) && decide (x ≤ int32Max)

/-- gemmlowp's `SaturatingRoundingDoublingHighMul(a, b)` for 32-bit integers, outside its one
saturating case (`a = b = −2^31`, impossible for a multiplier at least 0): `a b` plus `2^30`, or
plus `1 − 2^30` when `a b < 0`, divided by `2^31` with truncation toward zero. -/
def highMul (a b : Int) : Int :=
  let ab := a * b
  (ab + (if 0 ≤ ab then 2 ^ 30 else 1 - 2 ^ 30)).tdiv (2 ^ 31)

/-- gemmlowp's `RoundingDivideByPOT(x, e)`: `x` shifted right by `e` bits (rounded down), plus 1
when the bits shifted out exceed the threshold `(2^e − 1) / 2`, itself plus 1 for `x < 0`: the
nearest integer to `x / 2^e`, ties away from zero. -/
def divPot (x : Int) (e : Nat) : Int :=
  let mask : Int := 2 ^ e - 1
  let threshold := mask / 2 + (if x < 0 then 1 else 0)
  x / 2 ^ e + (if threshold < x % 2 ^ e then 1 else 0)

/-- CMSIS-NN's `arm_nn_doubling_high_mult_no_sat(a, b)`: `a b + 2^30` shifted right by 31 bits. -/
def highMulNoSat (a b : Int) : Int := (2 ^ 30 + a * b) / 2 ^ 31

/-- CMSIS-NN's `arm_nn_divide_by_power_of_two(x, e)`: `divPot` with the threshold raised when the
quotient, not `x`, is below 0. -/
def divPowerOfTwo (x : Int) (e : Nat) : Int :=
  let mask : Int := 2 ^ e - 1
  let r := x / 2 ^ e
  let threshold := mask / 2 + (if r < 0 then 1 else 0)
  if threshold < x % 2 ^ e then r + 1 else r

/-- The left shift of a signed shift: itself if above 0. -/
def left (s : Int) : Nat := s.toNat

/-- The right shift of a signed shift: its opposite if below 0. -/
def right (s : Int) : Nat := (-s).toNat

/-- The total right shift `31 − s` of the rules that round once. -/
def total (s : Int) : Nat := (31 - s).toNat

/-! ### The laws -/

/-- **A requantisation law**: how a runtime multiplies a 32-bit accumulator by a real factor and
rounds the result to an integer, before it adds the zero point and clamps. A law names the runtime
or the standard and its version; a law once released never changes, a different rule gets a new
one. The sources are listed in `Englib.Core.NeuralNet.Requant`. -/
inductive Law where
  /-- `onnx-qlinear-10`: the ONNX operators `QLinearConv` and `QLinearMatMul` as their
  specification states them: `m x` with the exact factor `m = x_scale · w_scale / y_scale`,
  rounded to nearest, ties to even. -/
  | onnxQLinear10 (m : Rat)
  /-- `onnxruntime-float32-1.20`: the portable kernel of ONNX Runtime 1.20: `x` rounded to
  `binary32`, times the `binary32` factor `m`, rounded to `binary32`, then rounded to the nearest
  integer, ties to even. -/
  | ortFloat32v1_20 (m : Rat)
  /-- `litert-xnnpack-float32-2.18`: the kernels of XNNPACK that LiteRT (TensorFlow Lite) 2.18 uses
  by default on phones and computers for 8-bit convolutions and dense layers: the same computation
  as the kernel of ONNX Runtime. -/
  | xnnpackFloat32v2_18 (m : Rat)
  /-- `litert-double-rounding-2.18`: LiteRT (TensorFlow Lite) 2.18,
  `MultiplyByQuantizedMultiplier` built without `TFLITE_SINGLE_ROUNDING`, with the multiplier
  `M / 2^31` and the shift `s`. -/
  | litertDouble2_18 (M s : Int)
  /-- `litert-single-rounding-2.18`: the same function built with `TFLITE_SINGLE_ROUNDING`. -/
  | litertSingle2_18 (M s : Int)
  /-- `cmsis-nn-double-rounding-7.0`: CMSIS-NN 7.0.0, `arm_nn_requantize` built without
  `CMSIS_NN_USE_SINGLE_ROUNDING`. -/
  | cmsisDouble7_0 (M s : Int)
  /-- `cmsis-nn-single-rounding-7.0`: the same function built with
  `CMSIS_NN_USE_SINGLE_ROUNDING`. -/
  | cmsisSingle7_0 (M s : Int)
  /-- `litert-average-2.18`: the division of the average pooling of LiteRT 2.18 (and of CMSIS-NN
  7.0.0): the sum of `n` entries divided by `n`, to nearest, ties away from zero. -/
  | litertAverage2_18 (n : Nat)
  deriving Repr, Inhabited, DecidableEq

/-- **What a law computes**, on unbounded integers; `Law.fits` says when the runtime's 32-bit
integers hold every number on the way. -/
def Law.run : Law → Int → Int
  | .onnxQLinear10 m, x => Float.rne (m * x)
  | .ortFloat32v1_20 m, x | .xnnpackFloat32v2_18 m, x =>
    Float.rne (Float.Binary.binary32.roundRaw (Float.Binary.binary32.roundRaw x * m))
  | .litertDouble2_18 M s, x => divPot (highMul (x * 2 ^ left s) M) (right s)
  | .litertSingle2_18 M s, x => (x * M + 2 ^ (total s - 1)) / 2 ^ total s
  | .cmsisDouble7_0 M s, x => divPowerOfTwo (highMulNoSat (x * 2 ^ left s) M) (right s)
  | .cmsisSingle7_0 M s, x => (x * M / 2 ^ (total s - 1) + 1) / 2
  | .litertAverage2_18 n, x =>
    (if 0 < x then x + (n / 2 : Nat) else x - (n / 2 : Nat)).tdiv n

/-- The conditions on the parameters: factors at least 0 (for the laws in `binary32`, a `binary32`
number below `2^31`, far from its overflow); `0 ≤ M < 2^31` and `−31 ≤ s ≤ 30`, as the sources
assert; at least one entry in an average. -/
def Law.valid : Law → Bool
  | .onnxQLinear10 m => decide (0 ≤ m)
  | .ortFloat32v1_20 m | .xnnpackFloat32v2_18 m => decide (0 ≤ m) && decide (m < 2 ^ 31) &&
    decide (Float.Binary.binary32.roundRaw m = m)
  | .litertDouble2_18 M s | .litertSingle2_18 M s | .cmsisDouble7_0 M s | .cmsisSingle7_0 M s =>
    decide (0 ≤ M) && decide (M ≤ int32Max) && decide (-31 ≤ s) && decide (s ≤ 30)
  | .litertAverage2_18 n => decide (0 < n)

/-- Whether the numbers that the runtime computes from `x` fit its 32-bit integers: `x`, unless the
law is a formula over exact numbers (ONNX); `x` after the left shift; the intermediate result of
CMSIS-NN's single rounding; the numerator of an average; and the result. -/
def Law.fits (L : Law) (x : Int) : Bool :=
  isInt32 (L.run x) &&
    match L with
    | .onnxQLinear10 _ => true
    | .ortFloat32v1_20 _ | .xnnpackFloat32v2_18 _ | .litertSingle2_18 _ _ => isInt32 x
    | .litertDouble2_18 _ s | .cmsisDouble7_0 _ s => isInt32 x && isInt32 (x * 2 ^ left s)
    | .cmsisSingle7_0 M s => isInt32 x &&
      (isInt32 (x * M / 2 ^ (total s - 1)) && isInt32 (x * M / 2 ^ (total s - 1) + 1))
    | .litertAverage2_18 n => isInt32 x &&
      (isInt32 (x + (n / 2 : Nat)) && isInt32 (x - (n / 2 : Nat)))

/-! ### A line through a law -/

/-- The real factor `p / q` that the law stands for. -/
def Law.slope : Law → Int × Nat
  | .onnxQLinear10 m | .ortFloat32v1_20 m | .xnnpackFloat32v2_18 m => (m.num, m.den)
  | .litertDouble2_18 M s | .cmsisDouble7_0 M s => (M * 2 ^ left s, 2 ^ (31 + right s))
  | .litertSingle2_18 M s | .cmsisSingle7_0 M s => (M, 2 ^ total s)
  | .litertAverage2_18 n => (1, n)

/-- For inputs of magnitude at most `B`: `e` with `|q · run x − p x| ≤ e`, for the factor `p / q`
of `Law.slope`. One rounding to nearest gives half of `q`; the first of two roundings adds `2^30`;
the `binary32` steps add their errors. -/
def Law.err (L : Law) (B : Int) : Int :=
  match L with
  | .onnxQLinear10 m => (m.den / 2 : Nat)
  | .ortFloat32v1_20 m | .xnnpackFloat32v2_18 m =>
    let F := Float.Binary.binary32
    let e₁ := F.u * B + F.eta
    let e₂ := F.u * ((B + e₁) * m) + F.eta
    ((m.den : Rat) * (1 / 2 + e₁ * m + e₂)).floor
  | .litertDouble2_18 _ s | .cmsisDouble7_0 _ s =>
    2 ^ 31 * (2 ^ right s / 2) + 2 ^ 30
  | .litertSingle2_18 _ s | .cmsisSingle7_0 _ s => 2 ^ (total s - 1)
  | .litertAverage2_18 n => (n / 2 : Nat)

/-! ### Names -/

/-- The name of a law in certificates. -/
def Law.name : Law → String
  | .onnxQLinear10 _ => "onnx-qlinear-10"
  | .ortFloat32v1_20 _ => "onnxruntime-float32-1.20"
  | .xnnpackFloat32v2_18 _ => "litert-xnnpack-float32-2.18"
  | .litertDouble2_18 _ _ => "litert-double-rounding-2.18"
  | .litertSingle2_18 _ _ => "litert-single-rounding-2.18"
  | .cmsisDouble7_0 _ _ => "cmsis-nn-double-rounding-7.0"
  | .cmsisSingle7_0 _ _ => "cmsis-nn-single-rounding-7.0"
  | .litertAverage2_18 _ => "litert-average-2.18"

/-- The law of a name that takes a real factor. -/
def Law.ofFactor : String → Option (Rat → Law)
  | "onnx-qlinear-10" => some .onnxQLinear10
  | "onnxruntime-float32-1.20" => some .ortFloat32v1_20
  | "litert-xnnpack-float32-2.18" => some .xnnpackFloat32v2_18
  | _ => none

/-- The law of a name that takes a 31-bit multiplier and a shift. -/
def Law.ofFixed : String → Option (Int → Int → Law)
  | "litert-double-rounding-2.18" => some .litertDouble2_18
  | "litert-single-rounding-2.18" => some .litertSingle2_18
  | "cmsis-nn-double-rounding-7.0" => some .cmsisDouble7_0
  | "cmsis-nn-single-rounding-7.0" => some .cmsisSingle7_0
  | _ => none

end Requant

end NeuralNet

end Englib
