/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Float
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.RoundingSemantics.Executable
public import FloatLib.Floats.Formats.BinaryInterchange.Format.Catalog

/-!
# Englib's rounding is FloatLib's

Englib's checkers round fractions with `Englib.Float.Binary.roundRaw`. FloatLib
(<https://github.com/lean-dojo/FloatLib>) has a much wider theory of floating point, proved about
its own definitions. Here the two are shown to be the same function, so that what FloatLib proves
about rounding holds for the numbers the checkers compute with.

## Main statements

* `Agrees`: a format of Englib and one of FloatLib have the same precision and smallest exponent.
* `roundAt_nearest`, `roundAt_up`, `roundAt_down`: rounding a fraction is the same in both.
* `toReal_roundRatScaled`: the number FloatLib's executable rounding of `n / d` stands for is
  Englib's, whenever it is finite.
* `agrees_binary16`, `agrees_binary32`, `agrees_binary64`, `agrees_binary128`.
-/

@[expose] public section

namespace Englib.FloatBridge

open Englib Englib.Float
open FloatLib.Numerics FloatLib.Floats.Formats.Flocq
open FloatLib.Floats.Formats.BinaryInterchange

/-- The two formats have the same precision and the same smallest exponent. -/
structure Agrees (B : Binary) (fmt : FloatFormat) : Prop where
  /-- Bits of the significand, the leading one included. -/
  precision : fmt.fracWidth + 1 = B.p
  /-- The exponent of the last bit of the smallest numbers. -/
  smallest : fmt.minSubnormalExponent = B.qmin

variable {B : Binary} {fmt : FloatFormat}

/-- Both choose the same exponent for the last kept bit of a number other than 0. -/
theorem cexp_eq (h : Agrees B fmt) {x : ℚ} (hx : x ≠ 0) :
    cexp binaryRadix (Model.fexpOf fmt) (x : ℝ) = B.quantum x := by
  have hx' : (x : ℝ) ≠ 0 := by exact_mod_cast hx
  have lead : Int.log binaryRadix.base |(x : ℝ)| = log2Q x := by
    obtain ⟨lo, hi⟩ := log2Q_spec hx
    rw [pow2_eq] at lo hi
    have lo' : (2 : ℝ) ^ log2Q x ≤ |(x : ℝ)| := by
      have := (Rat.cast_le (K := ℝ)).mpr lo
      push_cast at this
      exact this
    have hi' : |(x : ℝ)| < (2 : ℝ) ^ (log2Q x + 1) := by
      have := (Rat.cast_lt (K := ℝ)).mpr hi
      push_cast at this
      exact this
    have pos : 0 < |(x : ℝ)| := abs_pos.mpr hx'
    have base : (1 : ℕ) < 2 := one_lt_two
    have a : log2Q x ≤ Int.log 2 |(x : ℝ)| :=
      (Int.zpow_le_iff_le_log base pos).mp (by exact_mod_cast lo')
    have b : Int.log 2 |(x : ℝ)| < log2Q x + 1 :=
      (Int.lt_zpow_iff_log_lt base pos).mp (by exact_mod_cast hi')
    change Int.log 2 |(x : ℝ)| = log2Q x
    omega
  have prec : (fmt.fracWidth : ℤ) + 1 = B.p := by exact_mod_cast h.precision
  rw [cexp, magnitude, ite_eq_right hx', lead]
  change max (log2Q x + 1 - ((fmt.fracWidth : ℤ) + 1)) fmt.minSubnormalExponent = B.quantum x
  rw [h.smallest, prec, Binary.quantum, ite_eq_right hx]
  congr 1
  ring

/-- Both round a fraction to the nearest integer in the same way. -/
theorem nearestEven_eq (s : ℚ) : nearestEven (s : ℝ) = rne s := by
  have e : ⌊(s : ℝ)⌋ = s.floor := by rw [Rat.floor_cast]; rfl
  unfold nearestEven rne
  simp only [e]
  have lt : ((s : ℝ) - (s.floor : ℝ) < 1 / 2) ↔ s - (s.floor : ℚ) < 1 / 2 := by
    rw [← Rat.cast_lt (K := ℝ)]; push_cast; rfl
  have gt : ((s : ℝ) - (s.floor : ℝ) > 1 / 2) ↔ 1 / 2 < s - (s.floor : ℚ) := by
    rw [gt_iff_lt, ← Rat.cast_lt (K := ℝ)]; push_cast; rfl
  simp only [lt, gt, Int.even_iff]

/-- A rounding by a rule on integers that agrees with Englib's direction is Englib's rounding. -/
theorem round_eq (h : Agrees B fmt) (rnd : ℝ → ℤ) (d : Dir)
    (hrnd : ∀ s : ℚ, rnd (s : ℝ) = d.toInt s) (zero : d.toInt 0 = 0) (x : ℚ) :
    FloatLib.Floats.Formats.Flocq.round (β := binaryRadix) (fexp := Model.fexpOf fmt) rnd (x : ℝ) =
      (B.roundDirRaw d x : ℝ) := by
  have rnd0 : rnd 0 = 0 := by
    have := hrnd 0
    rw [Rat.cast_zero] at this
    rw [this, zero]
  by_cases hx : x = 0
  · subst hx
    rw [Rat.cast_zero, FloatLib.Floats.Formats.Flocq.round]
    simp [toReal, scaledMantissa, Binary.roundDirRaw, rnd0, zero]
  have scaled : scaledMantissa binaryRadix (Model.fexpOf fmt) (x : ℝ) =
      ((x / pow2 (B.quantum x) : ℚ) : ℝ) := by
    rw [scaledMantissa, cexp_eq h hx, bpow, pow2_eq, zpow_neg]
    push_cast
    rfl
  rw [FloatLib.Floats.Formats.Flocq.round, toReal, scaled, hrnd, cexp_eq h hx,
    Binary.roundDirRaw, bpow, pow2_eq]
  have two : binaryRadix.toReal = 2 := by norm_num [Radix.toReal, binaryRadix]
  rw [two]
  simp only [pow2_eq, Rat.cast_mul, Rat.cast_intCast, Rat.cast_zpow,
    Rat.cast_ofNat]

/-- **Rounding to nearest, ties to even, is the same function.** -/
theorem roundAt_nearest (h : Agrees B fmt) (x : ℚ) :
    Model.roundAt fmt (x : ℝ) .nearest = (B.roundRaw x : ℝ) := by
  have zero : Dir.toInt .tiesToEven 0 = 0 := by decide +kernel
  exact round_eq h nearestEven .tiesToEven nearestEven_eq zero x

/-- **Rounding toward `+∞` is the same function.** -/
theorem roundAt_up (h : Agrees B fmt) (x : ℚ) :
    Model.roundAt fmt (x : ℝ) .up = (B.roundDirRaw .towardPositive x : ℝ) := by
  refine round_eq h ceilRound .towardPositive (fun s => ?_) (by decide +kernel) x
  change ⌈(s : ℝ)⌉ = -(-s).floor
  rw [Rat.ceil_cast, show (-s).floor = ⌊-s⌋ from rfl, Int.floor_neg, neg_neg]

/-- **Rounding toward `−∞` is the same function.** -/
theorem roundAt_down (h : Agrees B fmt) (x : ℚ) :
    Model.roundAt fmt (x : ℝ) .down = (B.roundDirRaw .towardNegative x : ℝ) := by
  refine round_eq h floorRound .towardNegative (fun s => ?_) (by decide +kernel) x
  change ⌊(s : ℝ)⌋ = s.floor
  rw [Rat.floor_cast]
  rfl

/-- **FloatLib's executable rounding gives Englib's number**: when its result for the fraction of
sign `sign`, numerator `n` and denominator `d` is finite, it stands for `roundRaw` of that
fraction. -/
theorem toReal_roundRatScaled (h : Agrees B fmt) (hfmt : fmt.isIEEE = true) (sign : Bool)
    (n d : ℕ) (x : ℚ) (hx : Model.signedScaledRatToReal sign n d 0 = (x : ℝ))
    (finite : Model.isFinite (Model.roundRatScaled fmt sign n d 0) = true) :
    Model.toReal (Model.roundRatScaled fmt sign n d 0) = (B.roundRaw x : ℝ) := by
  rw [Model.toReal_roundRatScaled_eq_roundAt fmt sign n d 0 hfmt finite, hx]
  exact roundAt_nearest h x

/-- `binary16` of both. -/
theorem agrees_binary16 : Agrees Binary.binary16 FloatFormat.binary16 :=
  ⟨rfl, by decide +kernel⟩

/-- `binary32` of both. -/
theorem agrees_binary32 : Agrees Binary.binary32 FloatFormat.binary32 :=
  ⟨rfl, by decide +kernel⟩

/-- `binary64` of both. -/
theorem agrees_binary64 : Agrees Binary.binary64 FloatFormat.binary64 :=
  ⟨rfl, by decide +kernel⟩

/-- `binary128` of both. -/
theorem agrees_binary128 : Agrees Binary.binary128 FloatFormat.binary128 :=
  ⟨rfl, by decide +kernel⟩

end Englib.FloatBridge
