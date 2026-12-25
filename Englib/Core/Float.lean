/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Float.Defs
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Binary floating-point formats and rounding to nearest

A binary floating-point format (`Binary`: precision `p`, greatest exponent `emax`) and rounding
to nearest, ties to even, as an exact function on fractions: `x` is divided by `2^q`, the value
of its last kept bit, rounded to an integer and multiplied back (`Binary.roundRaw`). The
exponent `q` keeps `p` bits below the leading one, and never goes below the last bit of the
subnormal numbers (`Binary.quantum`). `Binary.round` adds overflow: no result when the rounded
value exceeds the largest finite number.

This is how the binary formats of IEEE 754-2019 round to nearest (`roundTiesToEven`), for the
finite results: the definitions follow its clauses 3.3 (the finite numbers of a format), 3.6
(the parameters of `binary16`, `binary32` and `binary64`) and 4.3.1 and 7.4 (rounding to nearest
and overflow), and are tested against the results of a conforming implementation (Python's
`float`), in `Tests/Float.lean`. They were checked against the text of the standard: every
operation rounds its exact result, with an unbounded exponent range (clauses 4.3 and 5.1);
overflow is a rounded result above the largest finite number (clause 7.4); subnormal results
are delivered (clause 7.5).
Infinities, NaNs and signed zeros are not modelled. The directed roundings (toward `+∞`, `−∞`
and `0`) are defined the same way (`Binary.roundDirRaw`), with twice the error bound.

## Main definitions

* `Binary`: a format; `Binary.binary16`, `binary32`, `binary64`, `binary128`,
  `binary64Extended`; `bfloat16`; `e5m2` and the grid of `E4M3` (`e4m3Grid`, cut at 448) of the
  OCP 8-bit Floating Point Specification (OFP8), Revision 1.0, 2023.
* `Binary.decode`, `Binary.decodeE4M3`: the number an encoding stands for (IEEE 754-2019,
  clause 3.4; OFP8, clause 5.1).
* `Float.rne`: rounding to the nearest integer, ties to even.
* `Binary.roundRaw`, `Binary.round`: rounding to nearest in a format, without and with
  overflow; `Binary.roundDirRaw`: rounding in any direction `Dir`.
* `Binary.u = 2^(−p)`, `Binary.eta = 2^(emin − p)`: the unit roundoff and half the spacing of
  the subnormal numbers.

## Main statements

* `Float.rne_err`: rounding to an integer moves a number by at most `1/2`.
* `Float.log2Q_spec`: `2 ^ log2Q x ≤ |x| < 2 ^ (log2Q x + 1)`.
* `Binary.roundRaw_err`: **the error model of rounding to nearest**,
  `|fl(x) − x| ≤ u |x| + eta`, proved from the definition (it is assumed, not proved, in most
  analyses of floating-point algorithms).
* `Binary.roundDirRaw_err`: the error model of every rounding direction,
  `|fl(x) − x| ≤ 2 u |x| + 2 eta`.
* `Binary.isFloat_roundRaw`, `Binary.roundRaw_nearest`: the result of rounding is a number of
  the format, and no number of the format is closer.
* `Binary.round_eq_some`: no overflow when `|x|` is at most the largest finite number;
  `Binary.abs_roundRaw_le_of_isFloat`: rounding does not pass a number of the format.
* `Binary.decode_spec`, `Binary.decodeE4M3_spec`: every decoded number is a finite number of the
  format.
* `Binary.bfloat16_decode`: `bfloat16` is the upper half of a `binary32` encoding;
  `Binary.bfloat16_isFloat_binary32`, `Binary.bfloat16_mul_isFloat_binary32`: its numbers, and
  their products unless tiny, are `binary32` numbers; `Binary.bfloat16_roundRaw_err`: its
  rounding error, `|fl(x) − x| ≤ |x| / 2^8 + 2^(−134)`.

## Tags

floating point, IEEE 754, rounding to nearest, unit roundoff, subnormal numbers

## Summary

- Contents: binary floating-point formats and rounding to nearest, ties to even, on fractions
- Results: **the error model `|fl(x) − x| ≤ u|x| + η` proved from the rounding**; no overflow
  below the largest finite number
-/

@[expose] public section

namespace Englib

namespace Float

/-- `pow2` is `2 ^ q`. -/
theorem pow2_eq (q : ℤ) : pow2 q = (2 : ℚ) ^ q := by
  cases q with
  | ofNat n => simp [pow2]
  | negSucc n => simp [pow2, zpow_negSucc]

theorem pow2_pos (q : ℤ) : 0 < pow2 q := by
  rw [pow2_eq]; positivity

/-- **Rounding to an integer moves a number by at most `1/2`.** -/
theorem rne_err (s : ℚ) : |(rne s : ℚ) - s| ≤ 1 / 2 := by
  have hf : (Rat.floor s : ℚ) ≤ s := by
    have := Int.floor_le s; exact this
  have hf' : s < (Rat.floor s : ℚ) + 1 := by
    have := Int.lt_floor_add_one s; exact this
  unfold rne
  simp only
  rw [abs_le]
  split_ifs with h1 h2 h3 <;> push_cast <;> constructor <;> linarith

/-- An integer within `N + 1/2` of `0` is within `N`. -/
theorem int_abs_le_of_le_half {k N : ℤ} (h : |(k : ℚ)| ≤ N + 1 / 2) : |k| ≤ N := by
  have h' : ((|k| : ℤ) : ℚ) < N + 1 := by push_cast; linarith
  have : |k| < N + 1 := by exact_mod_cast h'
  omega

/-- `|x|` as the quotient of the absolute value of the numerator by the denominator. -/
theorem abs_eq_natAbs_div (x : ℚ) : |x| = (x.num.natAbs : ℚ) / x.den := by
  conv_lhs => rw [← Rat.num_div_den x]
  rw [abs_div, Nat.cast_natAbs, Int.cast_abs]
  simp

/-- **`log2Q` is the exponent of the leading bit**: `2 ^ log2Q x ≤ |x| < 2 ^ (log2Q x + 1)`. -/
theorem log2Q_spec {x : ℚ} (hx : x ≠ 0) :
    pow2 (log2Q x) ≤ |x| ∧ |x| < pow2 (log2Q x + 1) := by
  have hn : x.num.natAbs ≠ 0 := by simpa using hx
  have hd : x.den ≠ 0 := x.den_nz
  set n := x.num.natAbs
  set d := x.den
  have ha := Nat.log2_self_le hn
  have ha' := Nat.lt_log2_self (n := n)
  have hb := Nat.log2_self_le hd
  have hb' := Nat.lt_log2_self (n := d)
  set a := n.log2
  set b := d.log2
  have hdq : (0 : ℚ) < d := by positivity
  have hA : (0 : ℚ) < 2 ^ a := by positivity
  have hB : (0 : ℚ) < 2 ^ b := by positivity
  have qa : (2 : ℚ) ^ a ≤ n := by exact_mod_cast ha
  have qa' : (n : ℚ) < 2 * 2 ^ a := by
    have : n < 2 ^ (a + 1) := ha'
    have : (n : ℚ) < 2 ^ (a + 1) := by exact_mod_cast this
    rw [pow_succ] at this; linarith
  have qb : (2 : ℚ) ^ b ≤ d := by exact_mod_cast hb
  have qb' : (d : ℚ) < 2 * 2 ^ b := by
    have : d < 2 ^ (b + 1) := hb'
    have : (d : ℚ) < 2 ^ (b + 1) := by exact_mod_cast this
    rw [pow_succ] at this; linarith
  rw [abs_eq_natAbs_div]
  unfold log2Q
  simp only [pow2_eq]
  have e1 : (2 : ℚ) ^ ((a : ℤ) - b) = 2 ^ a / 2 ^ b := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
  split_ifs with h
  · have hq : (d : ℚ) * 2 ^ a ≤ n * 2 ^ b := by exact_mod_cast h
    have e2 : (2 : ℚ) ^ ((a : ℤ) - b + 1) = 2 * 2 ^ a / 2 ^ b := by
      rw [zpow_add_one₀ (by norm_num), e1]; ring
    rw [e1, e2]
    constructor
    · rw [div_le_div_iff₀ hB hdq]; linarith
    · rw [div_lt_div_iff₀ hdq hB]; nlinarith
  · have hq : (n : ℚ) * 2 ^ b < d * 2 ^ a := by
      exact_mod_cast not_le.mp h
    have e2 : (2 : ℚ) ^ ((a : ℤ) - b - 1) = 2 ^ a / (2 * 2 ^ b) := by
      rw [zpow_sub_one₀ (by norm_num), e1]; field_simp
    have e3 : (2 : ℚ) ^ ((a : ℤ) - b - 1 + 1) = 2 ^ a / 2 ^ b := by
      rw [sub_add_cancel, e1]
    rw [e2, e3]
    constructor
    · rw [div_le_div_iff₀ (by positivity) hdq]; nlinarith
    · rw [div_lt_div_iff₀ hdq hB]; linarith

namespace Binary

/-- `eta` is half of `2 ^ qmin`, when `p ≥ 1`. -/
theorem eta_eq (B : Binary) (hp : 1 ≤ B.p) : B.eta = (2 : ℚ) ^ B.qmin / 2 := by
  unfold eta qmin
  have : ((B.p + B.emax - 1 : ℕ) : ℤ) = B.p + B.emax - 1 := by omega
  have h2 : (2 : ℤ) - B.emax - B.p = -((B.p + B.emax - 1 : ℕ) : ℤ) + 1 := by omega
  rw [h2, zpow_add_one₀ (by norm_num), zpow_neg, zpow_natCast]
  field_simp

/-- `2 ^ max a b ≤ 2 ^ a + 2 ^ b`. -/
theorem zpow_max_le (a b : ℤ) : (2 : ℚ) ^ max a b ≤ 2 ^ a + 2 ^ b := by
  have := zpow_pos (by norm_num : (0 : ℚ) < 2) a
  have := zpow_pos (by norm_num : (0 : ℚ) < 2) b
  rcases max_choice a b with h | h <;> rw [h] <;> linarith

/-- The error of rounding is at most half the value of the last kept bit. -/
theorem roundRaw_err_half (B : Binary) (x : ℚ) :
    |B.roundRaw x - x| ≤ pow2 (B.quantum x) / 2 := by
  unfold roundRaw
  simp only
  set P := pow2 (B.quantum x)
  have hP : 0 < P := pow2_pos _
  have : (rne (x / P) : ℚ) * P - x = ((rne (x / P) : ℚ) - x / P) * P := by
    field_simp
  rw [this, abs_mul, abs_of_pos hP]
  have := rne_err (x / P)
  nlinarith

/-- Half the value of the last kept bit is at most `u |x| + eta`. -/
theorem half_quantum_le (B : Binary) (hp : 1 ≤ B.p) (x : ℚ) :
    pow2 (B.quantum x) / 2 ≤ B.u * |x| + B.eta := by
  rw [eta_eq B hp, pow2_eq]
  unfold u quantum
  have hq := zpow_pos (by norm_num : (0 : ℚ) < 2) B.qmin
  split_ifs with h0
  · subst h0; simp
  · have hm := zpow_max_le (log2Q x - B.p + 1) B.qmin
    have hl := (log2Q_spec h0).1
    rw [pow2_eq] at hl
    have e : (2 : ℚ) ^ (log2Q x - B.p + 1) = 2 * (2 ^ log2Q x * (1 / 2 ^ B.p)) := by
      rw [zpow_add_one₀ (by norm_num), zpow_sub₀ (by norm_num), zpow_natCast]; ring
    have hp2 : (0 : ℚ) < 1 / 2 ^ B.p := by positivity
    have : 2 ^ log2Q x * (1 / 2 ^ B.p) ≤ 1 / 2 ^ B.p * |x| := by nlinarith
    linarith

/-- **The error model of rounding to nearest**: `|fl(x) − x| ≤ u |x| + eta`, for every
fraction `x`, with the exponent range unbounded above (no overflow). For a normal result the
relative error is at most `u = 2^(−p)`; among the subnormal numbers the absolute error is at
most `eta`. -/
theorem roundRaw_err (B : Binary) (hp : 1 ≤ B.p) (x : ℚ) :
    |B.roundRaw x - x| ≤ B.u * |x| + B.eta :=
  (roundRaw_err_half B x).trans (half_quantum_le B hp x)

lemma rfloor_le (s : ℚ) : (Rat.floor s : ℚ) ≤ s := by
  have := Int.floor_le s; exact this

lemma lt_rfloor_add_one (s : ℚ) : s < (Rat.floor s : ℚ) + 1 := by
  have := Int.lt_floor_add_one s; exact this

/-- Rounding to an integer in any direction moves a number by at most `1`. -/
theorem toInt_err (d : Dir) (s : ℚ) : |(d.toInt s : ℚ) - s| ≤ 1 := by
  have h1 := rfloor_le s
  have h2 := lt_rfloor_add_one s
  have h3 := rfloor_le (-s)
  have h4 := lt_rfloor_add_one (-s)
  cases d with
  | tiesToEven => exact (rne_err s).trans (by norm_num)
  | towardPositive =>
    simp only [Dir.toInt, Int.cast_neg]
    rw [abs_le]; constructor <;> linarith
  | towardNegative =>
    simp only [Dir.toInt]
    rw [abs_le]; constructor <;> linarith
  | towardZero =>
    simp only [Dir.toInt]
    split_ifs
    · rw [Int.cast_neg, abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith

/-- **The error model of every rounding direction**: `|fl(x) − x| ≤ 2 u |x| + 2 eta`, with the
exponent range unbounded above (no overflow): a directed rounding moves a number by less than
the value of its last kept bit, twice the bound of rounding to nearest. -/
theorem roundDirRaw_err (B : Binary) (hp : 1 ≤ B.p) (d : Dir) (x : ℚ) :
    |B.roundDirRaw d x - x| ≤ 2 * B.u * |x| + 2 * B.eta := by
  have h := half_quantum_le B hp x
  unfold roundDirRaw
  simp only
  set P := pow2 (B.quantum x)
  have hP : 0 < P := pow2_pos _
  have : (d.toInt (x / P) : ℚ) * P - x = ((d.toInt (x / P) : ℚ) - x / P) * P := by
    field_simp
  rw [this, abs_mul, abs_of_pos hP]
  have := toInt_err d (x / P)
  nlinarith

/-- Rounding to nearest is the direction `.tiesToEven`. -/
theorem roundDirRaw_tiesToEven (B : Binary) : B.roundDirRaw .tiesToEven = B.roundRaw := rfl

/-- `rne 0 = 0`. -/
theorem rne_zero : rne 0 = 0 := by
  have : Rat.floor 0 = 0 := by rw [Rat.floor_def]; rfl
  simp [rne, this]

/-- Rounding `0` gives `0`. -/
theorem roundRaw_zero (B : Binary) : B.roundRaw 0 = 0 := by
  simp [roundRaw, rne_zero]

/-- The largest finite number is `(2^p − 1) · 2^(emax − p + 1)`. -/
theorem maxFinite_eq (B : Binary) :
    B.maxFinite = ((2 : ℚ) ^ B.p - 1) * 2 ^ ((B.emax : ℤ) - B.p + 1) := by
  unfold maxFinite
  rw [zpow_add_one₀ (by norm_num), zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
  field_simp

/-- `2 ^ emax ≤` the largest finite number, when `p ≥ 1`. -/
theorem two_pow_emax_le (B : Binary) (hp : 1 ≤ B.p) : (2 : ℚ) ^ B.emax ≤ B.maxFinite := by
  unfold maxFinite
  have h2 : (2 : ℚ) ≤ 2 ^ B.p := by
    calc (2 : ℚ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ B.p := pow_le_pow_right₀ (by norm_num) hp
  have : (1 : ℚ) ≤ 2 - 2 / 2 ^ B.p := by
    rw [le_sub_comm, div_le_iff₀ (by positivity)]; linarith
  have := pow_pos (by norm_num : (0 : ℚ) < 2) B.emax
  nlinarith

/-- **No overflow below the largest finite number**: rounding a fraction `x` with
`|x| ≤ maxFinite` gives a finite number, at most `maxFinite` in magnitude. -/
theorem abs_roundRaw_le (B : Binary) (hp : 1 ≤ B.p) (he : 1 ≤ B.emax) {x : ℚ}
    (hx : |x| ≤ B.maxFinite) : |B.roundRaw x| ≤ B.maxFinite := by
  by_cases h0 : x = 0
  · subst h0; rw [roundRaw_zero, abs_zero]; exact le_trans (by positivity)
      (two_pow_emax_le B hp)
  obtain ⟨hl, hu⟩ := log2Q_spec h0
  rw [pow2_eq] at hl hu
  set e := log2Q x
  have hq : B.quantum x = max (e - B.p + 1) B.qmin := by simp [quantum, h0, e]
  set q := B.quantum x
  have hP : (0 : ℚ) < 2 ^ q := by positivity
  have hr : B.roundRaw x = (rne (x / 2 ^ q) : ℚ) * 2 ^ q := by
    simp [roundRaw, pow2_eq, q]
  have herr := rne_err (x / 2 ^ q)
  have hs : |x / 2 ^ q| = |x| / 2 ^ q := by rw [abs_div, abs_of_pos hP]
  rw [hr, abs_mul, abs_of_pos hP]
  by_cases hee : (B.emax : ℤ) ≤ e
  · -- the top binade: `e = emax`, `q = emax − p + 1`, and `|x| / 2^q ≤ 2^p − 1`
    have hmx := B.maxFinite_eq
    have hlt : |x| < (2 : ℚ) ^ ((B.emax : ℤ) + 1) := by
      rw [zpow_add_one₀ (by norm_num), zpow_natCast]
      have : B.maxFinite < 2 ^ B.emax * 2 := by
        unfold maxFinite
        have := pow_pos (by norm_num : (0 : ℚ) < 2) B.emax
        have : (0 : ℚ) < 2 / 2 ^ B.p := by positivity
        nlinarith
      linarith
    have heq : e = B.emax := by
      by_contra hne
      have : (B.emax : ℤ) + 1 ≤ e := by omega
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) this
      linarith
    have hqe : q = (B.emax : ℤ) - B.p + 1 := by
      rw [hq, heq]; unfold qmin; omega
    rw [hqe] at hs herr ⊢
    have hN : |x| / 2 ^ ((B.emax : ℤ) - B.p + 1) ≤ (2 : ℚ) ^ B.p - 1 := by
      rw [div_le_iff₀ (by positivity), ← hmx]; exact hx
    have hk : |(rne (x / 2 ^ ((B.emax : ℤ) - B.p + 1)) : ℚ)| ≤ ((2 ^ B.p - 1 : ℤ) : ℚ) + 1 / 2 := by
      push_cast
      have := abs_sub_abs_le_abs_sub (rne (x / 2 ^ ((B.emax : ℤ) - B.p + 1)) : ℚ)
        (x / 2 ^ ((B.emax : ℤ) - B.p + 1))
      linarith
    have hk' := int_abs_le_of_le_half hk
    have hk'' : |(rne (x / 2 ^ ((B.emax : ℤ) - B.p + 1)) : ℚ)| ≤ (2 : ℚ) ^ B.p - 1 := by
      have : ((|rne (x / 2 ^ ((B.emax : ℤ) - B.p + 1))| : ℤ) : ℚ) ≤ ((2 ^ B.p - 1 : ℤ) : ℚ) := by
        exact_mod_cast hk'
      push_cast at this; exact this
    rw [hmx]
    exact mul_le_mul_of_nonneg_right hk'' (by positivity)
  · -- below the top binade: `|x| / 2^q < 2^p`, and `2^(p + q) ≤ 2^emax`
    have hqge : e - B.p + 1 ≤ q := by rw [hq]; exact le_max_left _ _
    have hqle : q + B.p ≤ B.emax := by
      rw [hq]; unfold qmin; omega
    have hsx : |x| / 2 ^ q < (2 : ℚ) ^ B.p := by
      rw [div_lt_iff₀ hP]
      calc |x| < 2 ^ (e + 1) := hu
        _ ≤ 2 ^ ((B.p : ℤ) + q) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 2 ^ B.p * 2 ^ q := by rw [zpow_add₀ (by norm_num), zpow_natCast]
    have hk : |(rne (x / 2 ^ q) : ℚ)| ≤ ((2 ^ B.p : ℤ) : ℚ) + 1 / 2 := by
      push_cast
      have := abs_sub_abs_le_abs_sub (rne (x / 2 ^ q) : ℚ) (x / 2 ^ q)
      linarith
    have hk' := int_abs_le_of_le_half hk
    have hk'' : |(rne (x / 2 ^ q) : ℚ)| ≤ (2 : ℚ) ^ B.p := by
      have : ((|rne (x / 2 ^ q)| : ℤ) : ℚ) ≤ ((2 ^ B.p : ℤ) : ℚ) := by exact_mod_cast hk'
      push_cast at this; exact this
    calc |(rne (x / 2 ^ q) : ℚ)| * 2 ^ q ≤ 2 ^ B.p * 2 ^ q :=
          mul_le_mul_of_nonneg_right hk'' hP.le
      _ = 2 ^ ((B.p : ℤ) + q) := by rw [zpow_add₀ (by norm_num), zpow_natCast]
      _ ≤ 2 ^ (B.emax : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 2 ^ B.emax := zpow_natCast _ _
      _ ≤ B.maxFinite := two_pow_emax_le B hp

/-- `y` is a number of the format, the exponent range unbounded above: `y = m · 2^q` with
`|m| < 2^p` and `q ≥ qmin` (the finite numbers of IEEE 754-2019, clause 3.3, without the bound
`emax` on the exponent, which `round` checks through `maxFinite`). -/
def IsFloat (B : Binary) (y : ℚ) : Prop :=
  ∃ m q : ℤ, y = m * 2 ^ q ∧ |m| < 2 ^ B.p ∧ B.qmin ≤ q

/-- `quantum x` is at least `qmin`. -/
theorem qmin_le_quantum (B : Binary) (x : ℚ) : B.qmin ≤ B.quantum x := by
  unfold quantum; split_ifs
  · exact le_rfl
  · exact le_max_right _ _

/-- The integer of the rounding is at most `2^p` in magnitude. -/
theorem abs_rne_le (B : Binary) (x : ℚ) :
    |rne (x / 2 ^ B.quantum x)| ≤ 2 ^ B.p := by
  by_cases h0 : x = 0
  · subst h0; simp [rne_zero]
  obtain ⟨_, hu⟩ := log2Q_spec h0
  rw [pow2_eq] at hu
  have hqge : log2Q x - B.p + 1 ≤ B.quantum x := by
    simp only [quantum, h0, ↓reduceIte]; exact le_max_left _ _
  set q := B.quantum x
  have hP : (0 : ℚ) < 2 ^ q := by positivity
  have hsx : |x / 2 ^ q| < (2 : ℚ) ^ B.p := by
    rw [abs_div, abs_of_pos hP, div_lt_iff₀ hP]
    calc |x| < 2 ^ (log2Q x + 1) := hu
      _ ≤ 2 ^ ((B.p : ℤ) + q) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 2 ^ B.p * 2 ^ q := by rw [zpow_add₀ (by norm_num), zpow_natCast]
  have hk : |(rne (x / 2 ^ q) : ℚ)| ≤ ((2 ^ B.p : ℤ) : ℚ) + 1 / 2 := by
    push_cast
    have := abs_sub_abs_le_abs_sub (rne (x / 2 ^ q) : ℚ) (x / 2 ^ q)
    have := rne_err (x / 2 ^ q)
    linarith
  exact int_abs_le_of_le_half hk

/-- **Rounding gives a number of the format**: `m · 2^q` with `|m| < 2^p` and `q ≥ qmin`. -/
theorem isFloat_roundRaw (B : Binary) (hp : 1 ≤ B.p) (x : ℚ) : B.IsFloat (B.roundRaw x) := by
  have hr : B.roundRaw x = (rne (x / 2 ^ B.quantum x) : ℚ) * 2 ^ B.quantum x := by
    simp [roundRaw, pow2_eq]
  set k := rne (x / 2 ^ B.quantum x)
  have hk := B.abs_rne_le x
  have hq := B.qmin_le_quantum x
  rcases hk.lt_or_eq with hlt | heq
  · exact ⟨k, B.quantum x, hr, hlt, hq⟩
  · -- `|k| = 2^p`: the same number is `(k / 2) · 2^(q + 1)`
    have h2 : (2 : ℤ) ∣ k := by
      have : (2 : ℤ) ∣ |k| := by
        rw [heq]; exact dvd_pow_self 2 (by omega)
      exact (dvd_abs _ _).mp this
    obtain ⟨m, hm⟩ := h2
    refine ⟨m, B.quantum x + 1, ?_, ?_, by omega⟩
    · rw [hr, hm, zpow_add_one₀ (by norm_num)]; push_cast; ring
    · have : |k| = 2 * |m| := by rw [hm, abs_mul]; norm_num
      have h2p : (0 : ℤ) < 2 ^ B.p := by positivity
      linarith

/-- **`rne` rounds to the nearest integer**: no integer is closer to `s`. -/
theorem rne_nearest (s : ℚ) (n : ℤ) : |(rne s : ℚ) - s| ≤ |(n : ℚ) - s| := by
  have hf : (Rat.floor s : ℚ) ≤ s := Int.floor_le s
  have hf' : s < (Rat.floor s : ℚ) + 1 := Int.lt_floor_add_one s
  have hn : n ≤ Rat.floor s ∨ Rat.floor s + 1 ≤ n := by omega
  have hdist : s - Rat.floor s ≤ |(n : ℚ) - s| ∧ (Rat.floor s : ℚ) + 1 - s ≤ |(n : ℚ) - s| ∨
      s - Rat.floor s ≤ |(n : ℚ) - s| ∨ (Rat.floor s : ℚ) + 1 - s ≤ |(n : ℚ) - s| := by
    rcases hn with h | h
    · have : (n : ℚ) ≤ Rat.floor s := by exact_mod_cast h
      exact Or.inr (Or.inl (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith))
    · have : (Rat.floor s : ℚ) + 1 ≤ n := by exact_mod_cast h
      exact Or.inr (Or.inr (by rw [abs_of_nonneg (by linarith)]; linarith))
  unfold rne
  simp only
  split_ifs with h1 h2 h3 <;> push_cast <;>
    rcases hdist with ⟨_, _⟩ | h | h <;>
    first
    | (rw [abs_of_nonneg (by linarith)]; linarith)
    | (rw [abs_of_nonpos (by linarith)]; linarith)

/-- **Rounding is to the nearest number of the format**: no number `y` of the format (exponent
range unbounded above) is closer to `x` than `roundRaw x`. -/
theorem roundRaw_nearest (B : Binary) (x : ℚ) {y : ℚ} (hy : B.IsFloat y) :
    |B.roundRaw x - x| ≤ |y - x| := by
  obtain ⟨m, q', rfl, hm, hq'⟩ := hy
  set q := B.quantum x
  have hP : (0 : ℚ) < 2 ^ q := by positivity
  have hr : B.roundRaw x = (rne (x / 2 ^ q) : ℚ) * 2 ^ q := by simp [roundRaw, pow2_eq, q]
  by_cases hqq : q ≤ q'
  · -- `y` is a multiple of `2^q`: compare the integers
    obtain ⟨t, ht⟩ : ∃ t : ℕ, q' = q + t := ⟨(q' - q).toNat, by omega⟩
    have hy : (m : ℚ) * 2 ^ q' = ((m * 2 ^ t : ℤ) : ℚ) * 2 ^ q := by
      rw [ht, zpow_add₀ (by norm_num), zpow_natCast]; push_cast; ring
    have e1 : B.roundRaw x - x = ((rne (x / 2 ^ q) : ℚ) - x / 2 ^ q) * 2 ^ q := by
      rw [hr]; field_simp
    have e2 : ((m * 2 ^ t : ℤ) : ℚ) * 2 ^ q - x = (((m * 2 ^ t : ℤ) : ℚ) - x / 2 ^ q) * 2 ^ q := by
      field_simp
    rw [hy, e1, e2, abs_mul, abs_mul, abs_of_pos hP]
    exact mul_le_mul_of_nonneg_right (rne_nearest _ _) hP.le
  · -- `y` has a finer last bit: it lies below `2^e − 2^(q−1)` in magnitude, `x` above `2^e`
    have h0 : x ≠ 0 := by
      intro h0; apply hqq; simp only [q, quantum, h0, ↓reduceIte]; exact hq'
    have hqe : q = log2Q x - B.p + 1 := by
      simp only [q, quantum, h0, ↓reduceIte] at hqq ⊢
      omega
    obtain ⟨hl, _⟩ := log2Q_spec h0
    rw [pow2_eq] at hl
    have hm' : |m| ≤ 2 ^ B.p - 1 := by omega
    have hm'' : (|m| : ℚ) ≤ 2 ^ B.p - 1 := by exact_mod_cast hm'
    have hpow : (2 : ℚ) ^ q' ≤ 2 ^ (q - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2p : (1 : ℚ) ≤ 2 ^ B.p := one_le_pow₀ (by norm_num)
    have hyb : |(m : ℚ) * 2 ^ q'| ≤ 2 ^ log2Q x - 2 ^ (q - 1) := by
      have e : (2 : ℚ) ^ log2Q x = 2 ^ B.p * 2 ^ (q - 1) := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ q'), e]
      have := abs_nonneg (m : ℚ)
      have : ((|m| : ℤ) : ℚ) = |(m : ℚ)| := Int.cast_abs
      nlinarith [zpow_pos (by norm_num : (0 : ℚ) < 2) q']
    have hh := B.roundRaw_err_half x
    rw [pow2_eq] at hh
    have hhalf : (2 : ℚ) ^ q / 2 = 2 ^ (q - 1) := by
      rw [zpow_sub_one₀ (by norm_num)]; ring
    have := abs_sub_abs_le_abs_sub x ((m : ℚ) * 2 ^ q')
    rw [abs_sub_comm] at this
    linarith

/-- **No overflow below the largest finite number**: `round` gives the rounded value. -/
theorem round_eq_some (B : Binary) (hp : 1 ≤ B.p) (he : 1 ≤ B.emax) {x : ℚ}
    (hx : |x| ≤ B.maxFinite) : B.round x = some (B.roundRaw x) := by
  have h := abs_roundRaw_le B hp he hx
  have hle : (if B.roundRaw x < 0 then -B.roundRaw x else B.roundRaw x) ≤ B.maxFinite := by
    split_ifs with hn
    · rw [abs_of_neg hn] at h; exact h
    · rw [abs_of_nonneg (not_lt.mp hn)] at h; exact h
  unfold round
  simp [hle]


/-- A signed natural number below `2 ^ p` times `2 ^ q`, `q ≥ qmin`, is a number of the format,
and at most the largest finite number when `q ≤ emax − p + 1`. -/
lemma signed_isFloat (B : Binary) {s : ℚ} (hs : s = 1 ∨ s = -1) {n : ℕ} {q : ℤ}
    (hn : n < 2 ^ B.p) (hq : B.qmin ≤ q) (hq' : q ≤ (B.emax : ℤ) - B.p + 1) :
    B.IsFloat (s * n * 2 ^ q) ∧ |s * n * 2 ^ q| ≤ B.maxFinite := by
  have hn' : (n : ℚ) ≤ 2 ^ B.p - 1 := by
    have : n + 1 ≤ 2 ^ B.p := hn
    have : ((n + 1 : ℕ) : ℚ) ≤ ((2 ^ B.p : ℕ) : ℚ) := by exact_mod_cast this
    push_cast at this; linarith
  have hab : |s * n * 2 ^ q| = n * 2 ^ q := by
    have h2 := zpow_nonneg (by norm_num : (0 : ℚ) ≤ 2) q
    rcases hs with rfl | rfl <;> simp [abs_mul, abs_of_nonneg h2]
  refine ⟨?_, ?_⟩
  · rcases hs with rfl | rfl
    · refine ⟨n, q, by push_cast; ring, ?_, hq⟩
      simpa using (show ((n : ℤ)) < 2 ^ B.p by exact_mod_cast hn)
    · refine ⟨-(n : ℤ), q, by push_cast; ring, ?_, hq⟩
      simpa using (show ((n : ℤ)) < 2 ^ B.p by exact_mod_cast hn)
  · rw [hab, maxFinite_eq]
    exact mul_le_mul hn' (zpow_le_zpow_right₀ (by norm_num) hq') (by positivity)
      (by have := (show (1 : ℚ) ≤ 2 ^ B.p from one_le_pow₀ (by norm_num)); linarith)

/-- **A decoded number is a finite number of the format** (`IsFloat`), at most the largest
finite number in magnitude, for a format whose `emax` is `2^(w − 1) − 1` (as every binary
interchange format of IEEE 754-2019, clause 3.4), `p ≥ 1` and `emax ≥ 1`. -/
theorem decode_spec (B : Binary) (hp : 1 ≤ B.p) (he : 1 ≤ B.emax)
    (hB : B.emax + 1 = 2 ^ (B.expBits - 1)) {bits : ℕ} {x : ℚ} (h : B.decode bits = some x) :
    B.IsFloat x ∧ |x| ≤ B.maxFinite := by
  unfold decode decodeParts at h
  simp only at h
  have hw1 : 1 ≤ B.expBits := by simp [expBits]
  have h2w : 2 ^ B.expBits = 2 * (B.emax + 1) := by
    rw [hB, ← pow_succ']; congr 1
  have hT : bits % 2 ^ (B.p - 1) < 2 ^ (B.p - 1) := Nat.mod_lt _ (by positivity)
  have hE : (bits / 2 ^ (B.p - 1)) % 2 ^ B.expBits < 2 ^ B.expBits := Nat.mod_lt _ (by positivity)
  have hs : ∀ c : Bool, ((if c then (-1 : ℚ) else 1) = 1 ∨
      (if c then (-1 : ℚ) else 1) = -1) := fun c => by cases c <;> simp
  have hpp : (2 : ℕ) ^ (B.p - 1) * 2 = 2 ^ B.p := by
    rw [← pow_succ]; congr 1; omega
  have hq0 : B.qmin ≤ (B.emax : ℤ) - B.p + 1 := by unfold qmin; omega
  generalize decide ((bits / 2 ^ (B.p - 1 + B.expBits)) % 2 = 1) = neg at h
  generalize hT' : bits % 2 ^ (B.p - 1) = T at h hT
  generalize hE' : (bits / 2 ^ (B.p - 1)) % 2 ^ B.expBits = E at h hE
  split_ifs at h with h1 h2
  · simp at h
  · simp only [Option.map, Option.some.injEq] at h
    subst h
    rw [pow2_eq]
    exact signed_isFloat B (hs neg) (n := T) (by omega) le_rfl hq0
  · simp only [Option.map, Option.some.injEq] at h
    subst h
    rw [pow2_eq]
    have hE2 : E ≤ 2 * B.emax := by omega
    refine signed_isFloat B (hs neg) (n := 2 ^ (B.p - 1) + T) (by omega) ?_ ?_
    · unfold qmin; omega
    · omega


/-- A signed natural number below `2 ^ p` times `2 ^ q`, `q ≥ qmin`, is a number of the format
(with the exponent unbounded above). -/
lemma signed_isFloat' (B : Binary) {s : ℚ} (hs : s = 1 ∨ s = -1) {n : ℕ} {q : ℤ}
    (hn : n < 2 ^ B.p) (hq : B.qmin ≤ q) : B.IsFloat (s * n * 2 ^ q) := by
  rcases hs with rfl | rfl
  · refine ⟨n, q, by push_cast; ring, ?_, hq⟩
    simpa using (show ((n : ℤ)) < 2 ^ B.p by exact_mod_cast hn)
  · refine ⟨-(n : ℤ), q, by push_cast; ring, ?_, hq⟩
    simpa using (show ((n : ℤ)) < 2 ^ B.p by exact_mod_cast hn)

/-- The opposite of a number of the format is one. -/
lemma IsFloat.neg {B : Binary} {y : ℚ} (h : B.IsFloat y) : B.IsFloat (-y) := by
  obtain ⟨m, q, rfl, hm, hq⟩ := h
  exact ⟨-m, q, by push_cast; ring, by simpa using hm, hq⟩

/-- **Rounding does not pass a number of the format**: if `M` is a number of the format and
`|x| ≤ M`, then `|roundRaw x| ≤ M` (rounding to nearest is monotone). -/
theorem abs_roundRaw_le_of_isFloat (B : Binary) {M x : ℚ} (hM : B.IsFloat M) (hx : |x| ≤ M) :
    |B.roundRaw x| ≤ M := by
  have h1 := B.roundRaw_nearest x hM
  have h2 := B.roundRaw_nearest x hM.neg
  rw [abs_le] at hx
  rw [abs_le]
  constructor
  · by_contra hc
    push Not at hc
    rw [abs_of_neg (by linarith : B.roundRaw x - x < 0), abs_of_nonpos (by linarith)] at h2
    linarith
  · by_contra hc
    push Not at hc
    rw [abs_of_pos (by linarith : 0 < B.roundRaw x - x), abs_of_nonneg (by linarith)] at h1
    linarith

/-- **A decoded `E4M3` number is a number of its grid, at most 448 in magnitude** (OFP8 Revision
1.0, clause 5.1, Table 2). -/
theorem decodeE4M3_spec {bits : ℕ} {x : ℚ} (h : decodeE4M3 bits = some x) :
    e4m3Grid.IsFloat x ∧ |x| ≤ e4m3Max := by
  unfold decodeE4M3 decodeE4M3Parts at h
  simp only at h
  have hs : ∀ c : Bool, ((if c then (-1 : ℚ) else 1) = 1 ∨
      (if c then (-1 : ℚ) else 1) = -1) := fun c => by cases c <;> simp
  have hM : bits % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have hE : (bits / 8) % 16 < 16 := Nat.mod_lt _ (by norm_num)
  generalize decide ((bits / 128) % 2 = 1) = neg at h
  generalize bits % 8 = M at h hM
  generalize (bits / 8) % 16 = E at h hE
  have hq : e4m3Grid.qmin = -9 := by simp [qmin, e4m3Grid]
  have hp : e4m3Grid.p = 4 := rfl
  have habs : ∀ (c : Bool) (n : ℕ) (q : ℤ),
      |(if c then (-1 : ℚ) else 1) * n * 2 ^ q| = n * 2 ^ q := fun c n q => by
    have := zpow_nonneg (by norm_num : (0 : ℚ) ≤ 2) q
    cases c <;> simp [abs_mul, abs_of_nonneg this]
  split_ifs at h with h1 h2
  · simp at h
  · simp only [Option.map, Option.some.injEq] at h
    subst h
    rw [pow2_eq]
    refine ⟨signed_isFloat' _ (hs neg) (by rw [hp]; omega) (by rw [hq]), ?_⟩
    rw [habs, e4m3Max]
    have : (M : ℚ) ≤ 7 := by exact_mod_cast (by omega : M ≤ 7)
    have h9 : (2 : ℚ) ^ (-9 : ℤ) = 1 / 512 := by norm_num
    rw [h9]; linarith
  · simp only [Option.map, Option.some.injEq] at h
    subst h
    rw [pow2_eq]
    refine ⟨signed_isFloat' _ (hs neg) (by rw [hp]; omega) (by rw [hq]; omega), ?_⟩
    rw [habs, e4m3Max]
    have hE1 : 1 ≤ E := by omega
    by_cases h15 : E = 15
    · subst h15
      have : ((8 + M : ℕ) : ℚ) ≤ 14 := by exact_mod_cast (by omega : 8 + M ≤ 14)
      have : (2 : ℚ) ^ (((15 : ℕ) : ℤ) - 10) = 32 := by norm_num
      rw [this]; linarith
    · have : ((8 + M : ℕ) : ℚ) ≤ 15 := by exact_mod_cast (by omega : 8 + M ≤ 15)
      have hle : (2 : ℚ) ^ ((E : ℤ) - 10) ≤ 2 ^ (4 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have : (2 : ℚ) ^ (4 : ℤ) = 16 := by norm_num
      have := zpow_nonneg (by norm_num : (0 : ℚ) ≤ 2) ((E : ℤ) - 10)
      nlinarith

/-! ### `bfloat16`, the upper half of `binary32` -/

/-- The exponent field of `bfloat16` has 8 bits. -/
theorem expBits_bfloat16 : bfloat16.expBits = 8 := by decide

/-- The exponent field of `binary32` has 8 bits. -/
theorem expBits_binary32 : binary32.expBits = 8 := by decide

/-- **`bfloat16` is `binary32` cut to its upper 16 bits**: the 16 low bits of `bits`, decoded as
`bfloat16`, give the number (or the infinity or NaN: `none` for both) that they give as the high
half of a `binary32` encoding whose low half is zero. So widening `bfloat16` to `binary32` pads
16 zero bits and is exact. Encodings only: it says nothing about how a program rounds a
`binary32` number to `bfloat16`. -/
theorem bfloat16_decode (bits : ℕ) :
    bfloat16.decode bits = binary32.decode (bits * 2 ^ 16) := by
  unfold decode decodeParts
  rw [expBits_bfloat16, expBits_binary32]
  have hp : bfloat16.p - 1 = 7 := rfl
  have hp' : binary32.p - 1 = 23 := rfl
  have h23 : (2 : ℕ) ^ 23 = 2 ^ 7 * 2 ^ 16 := by norm_num
  have h31 : (2 : ℕ) ^ (23 + 8) = 2 ^ (7 + 8) * 2 ^ 16 := by norm_num
  have hT : bits * 2 ^ 16 % 2 ^ 23 = bits % 2 ^ 7 * 2 ^ 16 := by
    rw [h23, Nat.mul_mod_mul_right]
  have hE : bits * 2 ^ 16 / 2 ^ 23 = bits / 2 ^ 7 := by
    rw [h23, Nat.mul_div_mul_right _ _ (by positivity)]
  have hS : bits * 2 ^ 16 / 2 ^ (23 + 8) = bits / 2 ^ (7 + 8) := by
    rw [h31, Nat.mul_div_mul_right _ _ (by positivity)]
  rw [hp, hp']
  dsimp only
  rw [hT, hE, hS]
  have hq : bfloat16.qmin = -133 := rfl
  have hq' : binary32.qmin = -149 := rfl
  have he : (bfloat16.emax : ℤ) = 127 := rfl
  have he' : (binary32.emax : ℤ) = 127 := rfl
  rw [hq, hq', he, he']
  generalize bits % 2 ^ 7 = T
  generalize bits / 2 ^ 7 % 2 ^ 8 = E
  generalize decide (bits / 2 ^ (7 + 8) % 2 = 1) = neg
  split_ifs <;> simp only [Option.map_some, Option.map_none, pow2_eq]
  · congr 1
    rw [show (-149 : ℤ) = -133 + -16 by norm_num, zpow_add₀ (by norm_num)]
    push_cast; ring
  · congr 1
    rw [show (E : ℤ) - 127 - (23 : ℕ) = (E : ℤ) - 127 - (7 : ℕ) + -16 by push_cast; ring,
      zpow_add₀ (by norm_num)]
    push_cast; ring

/-- A number of a format is a number of every format with at least its precision and at most
its least exponent of the last bit `qmin` (exponent range unbounded above). -/
theorem IsFloat.mono {B B' : Binary} (hp : B.p ≤ B'.p) (hq : B'.qmin ≤ B.qmin) {y : ℚ}
    (h : B.IsFloat y) : B'.IsFloat y := by
  obtain ⟨m, q, rfl, hm, hq0⟩ := h
  refine ⟨m, q, rfl, hm.trans_le ?_, hq.trans hq0⟩
  exact pow_le_pow_right₀ (by norm_num) hp

/-- **Rounding keeps the numbers of the format**: `roundRaw x = x` when `x` is a number of the
format (exponent range unbounded above; `round` adds the check for overflow). -/
theorem roundRaw_eq_self (B : Binary) {x : ℚ} (hx : B.IsFloat x) : B.roundRaw x = x := by
  have := B.roundRaw_nearest x hx
  rw [sub_self, abs_zero] at this
  exact sub_eq_zero.mp (abs_nonpos_iff.mp this)

/-- **Every `bfloat16` number is a `binary32` number** (precision 8 ≤ 24, last bit `2^(−133)`
at the least, a multiple of `2^(−149)`): converting `bfloat16` to `binary32` is exact
(`roundRaw_eq_self`). -/
theorem bfloat16_isFloat_binary32 {y : ℚ} (h : bfloat16.IsFloat y) : binary32.IsFloat y :=
  h.mono (by decide) (by decide)

/-- **The product of two `bfloat16` numbers is a `binary32` number** unless it is not zero and
below `2^(−134)` in magnitude: its significand has at most 16 bits, at most the 24 of
`binary32`, and its last bit is at least `2^(−149)` once the product is at least `2^(−134)`. So
a `binary32` multiply-accumulate unit computes such products exactly (`roundRaw_eq_self`; the
overflow above the largest `binary32` number is checked apart). A tiny product, below
`2^(−134)`, may lose bits: it is rounded among the subnormal numbers of `binary32`. This is the
reason the products of `bfloat16` weights and activations may be taken exact (`"products":
"exact"` in `relu-float-bounds`), the inputs then being `bfloat16` numbers: an assumption on
the program, not checked by this theorem. Hardware that flushes `binary32` subnormal results to
zero may also flush a product below `2^(−126)`, which this theorem does not cover. -/
theorem bfloat16_mul_isFloat_binary32 {a b : ℚ} (ha : bfloat16.IsFloat a)
    (hb : bfloat16.IsFloat b) (h : a * b = 0 ∨ 1 / 2 ^ 134 ≤ |a * b|) :
    binary32.IsFloat (a * b) := by
  obtain ⟨m, q, rfl, hm, hq⟩ := ha
  obtain ⟨n, r, rfl, hn, hr⟩ := hb
  have hq' : (-133 : ℤ) ≤ q := hq
  have hr' : (-133 : ℤ) ≤ r := hr
  have e : (m : ℚ) * 2 ^ q * (n * 2 ^ r) = ((m * n : ℤ) : ℚ) * 2 ^ (q + r) := by
    rw [zpow_add₀ (by norm_num)]; push_cast; ring
  have hmn : |m * n| < 2 ^ 16 := by
    rw [abs_mul]
    have hm8 : |m| < 2 ^ 8 := hm
    have hn8 : |n| < 2 ^ 8 := hn
    nlinarith [abs_nonneg m, abs_nonneg n]
  have h24 : |m * n| < 2 ^ binary32.p := hmn.trans_le (by decide)
  by_cases hs : (-149 : ℤ) ≤ q + r
  · exact ⟨m * n, q + r, e, h24, hs⟩
  · rw [e] at h ⊢
    rcases h with h0 | hlow
    · rw [h0]; exact ⟨0, binary32.qmin, by simp, by simp, le_rfl⟩
    · exfalso
      have hmn' : ((|m * n| : ℤ) : ℚ) ≤ 2 ^ 16 - 1 := by
        have : |m * n| ≤ 2 ^ 16 - 1 := by omega
        exact_mod_cast this
      have hz : (2 : ℚ) ^ (q + r) ≤ 2 ^ (-150 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ (q + r)), ← Int.cast_abs] at hlow
      have h0 : (0 : ℚ) ≤ ((|m * n| : ℤ) : ℚ) := by exact_mod_cast abs_nonneg _
      have : ((|m * n| : ℤ) : ℚ) * 2 ^ (q + r) ≤ (2 ^ 16 - 1) * 2 ^ (-150 : ℤ) :=
        mul_le_mul hmn' hz (by positivity) (by norm_num)
      norm_num at this hlow
      linarith

/-- **The error of rounding to `bfloat16`**, to nearest, ties to even (`roundRaw_err` with
`u = 2^(−8)` and `eta = 2^(−134)`): `|fl(x) − x| ≤ |x| / 2^8 + 2^(−134)`, the exponent range
unbounded above. Not covered: subnormal results flushed to zero (`Fmt.flush`), other rounding
directions (`roundDirRaw_err`), overflow (`round`). -/
theorem bfloat16_roundRaw_err (x : ℚ) :
    |bfloat16.roundRaw x - x| ≤ |x| / 2 ^ 8 + 1 / 2 ^ 134 := by
  have := bfloat16.roundRaw_err (by decide) x
  have hu : bfloat16.u = 1 / 2 ^ 8 := rfl
  have he : bfloat16.eta = 1 / 2 ^ 134 := rfl
  rw [hu, he] at this
  linarith

end Binary

end Float

end Englib
