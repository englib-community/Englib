/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.UnitCheck.Defs
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Units of measurement in equations: consistent dimensions, exact conversions

Code computes with numbers, each standing for a quantity in some unit: a speed in km/h, a
pressure in bar, an angle in degrees. An equation of the code, `y = c · x₁^p₁ · x₂^p₂ ⋯`, is right
when the physical relation it stands for, `Y = k · X₁^p₁ · X₂^p₂ ⋯` (`k` a physical constant, or
1 for a conversion), has the same dimension on both sides **and** the coefficient `c` is `k`
times the ratio of the sizes of the units. A sum is right when each of its terms is. Mixing
kilometres and metres, degrees and radians, or hours and seconds breaks the second condition,
not the first: both are checked, exactly.

Sizes are exact numbers `q · πᵉ` (`Scale`), so that a degree (`π/180` rad) or a revolution
(`2π` rad) is exact. A coefficient written in the code without `π` (`0.017453`) may be compared
with a target containing `π` within a relative error, through 20-decimal bounds of `π`.

## Main definitions

* `UnitCheck.Scale.val`: the real number `q · πᵉ`.

## Main statements

* `UnitCheck.close_sound`: **if `close c t tol` passes, `|c − t| ≤ tol · |t|`** as real numbers.
* `UnitCheck.Term.physical`: **if a term passes, then for all numbers in their units, the code's
  term times the size of the left side's unit is the physical term, within the relative error
  allowed** (exactly, with 0), and the dimensions of both sides agree.

## Implementation notes

The catalogue of units (`UnitCheck.siUnits`, `UnitCheck.otherUnits`, `UnitCheck.prefixes`) is
transcribed from the SI Brochure (see `Englib.Core.UnitCheck.Defs`). The dimensions are
exponents of the SI base units, as in `Englib.Core.Units`, with integer exponents; further base
units (a bit, a currency) may be declared by a certificate.

## Summary

- Contents: units as exact sizes and dimensions, the SI units, prefixes and accepted non-SI
  units, terms of equations
- Results: **dimensional consistency and exact conversion factors** of the equations of a
  program
-/

@[expose] public section

namespace Englib

namespace UnitCheck

open Real

/-- The real number `q · πᵉ`. -/
noncomputable def Scale.val (a : Scale) : ℝ := (a.q : ℝ) * π ^ a.e

/-- The value of `one`. -/
theorem Scale.val_one : Scale.one.val = 1 := by simp [Scale.one, Scale.val]

/-- `mul` multiplies values. -/
theorem Scale.val_mul (a b : Scale) : (a.mul b).val = a.val * b.val := by
  simp only [Scale.mul, Scale.val, Rat.cast_mul]
  rw [zpow_add₀ Real.pi_ne_zero]
  ring

/-- `inv` inverts the value. -/
theorem Scale.val_inv (a : Scale) : a.inv.val = a.val⁻¹ := by
  simp only [Scale.inv, Scale.val, Rat.cast_inv, zpow_neg, mul_inv]

/-- `zpow` raises the value to the power. -/
theorem Scale.val_zpow (a : Scale) (p : Int) : (a.zpow p).val = a.val ^ p := by
  unfold Scale.zpow Scale.val
  rw [mul_zpow, ← zpow_mul, mul_comm a.e p]
  split_ifs with hp
  · simp only [Rat.cast_pow]
    rw [← zpow_natCast, Int.toNat_of_nonneg hp]
  · simp only [Rat.cast_inv, Rat.cast_pow]
    congr 1
    rw [← zpow_natCast, ← zpow_neg, Int.ofNat_natAbs_of_nonpos (by omega), neg_neg]

/-- The value of `prodScale` is the product of the factors' sizes to their powers. -/
theorem val_prodScale (fs : List Factor) :
    (prodScale fs).val = (fs.map fun f => f.s.val ^ f.p).prod := by
  induction fs with
  | nil => exact Scale.val_one
  | cons f fs ih => simp [prodScale, Scale.val_mul, Scale.val_zpow, ih]

/-- `ratAbs` is the absolute value. -/
theorem ratAbs_eq (x : Rat) : ((ratAbs x : Rat) : ℝ) = |(x : ℝ)| := by
  unfold ratAbs
  split_ifs with h
  · rw [abs_of_neg (by exact_mod_cast h)]; push_cast; rfl
  · rw [abs_of_nonneg (by exact_mod_cast not_lt.1 h)]

/-- `piLo < π` (`Real.pi_gt_d20`). -/
theorem piLo_lt : (piLo : ℝ) < π := by
  have := Real.pi_gt_d20
  unfold piLo; push_cast; norm_num at this ⊢; linarith

/-- `π < piHi` (`Real.pi_lt_d20`). -/
theorem lt_piHi : π < (piHi : ℝ) := by
  have := Real.pi_lt_d20
  unfold piHi; push_cast; norm_num at this ⊢; linarith

/-- `piLo` is positive. -/
theorem piLo_pos : (0 : ℝ) < piLo := by unfold piLo; norm_num

/-- Bounds of `πᵉ`. -/
theorem piPow_mem (e : Int) : (((piPow e).1 : Rat) : ℝ) ≤ π ^ e ∧ π ^ e ≤ (((piPow e).2 : Rat) : ℝ)
    := by
  have h1 := piLo_lt.le
  have h2 := lt_piHi.le
  have h0 := piLo_pos
  unfold piPow
  split_ifs with he
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le he
    simp only [Int.toNat_natCast, Rat.cast_pow, zpow_natCast]
    exact ⟨pow_le_pow_left₀ h0.le h1 n, pow_le_pow_left₀ (by linarith) h2 n⟩
  · obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat (by omega : e ≤ 0)
    subst hn
    simp only [Int.natAbs_neg, Int.natAbs_natCast, Rat.cast_inv, Rat.cast_pow, zpow_neg,
      zpow_natCast]
    have hp : (0 : ℝ) < π ^ n := pow_pos Real.pi_pos n
    have hl : (0 : ℝ) < (piLo : ℝ) ^ n := pow_pos h0 n
    exact ⟨inv_anti₀ hp (pow_le_pow_left₀ (by linarith [Real.pi_pos]) h2 n),
      inv_anti₀ hl (pow_le_pow_left₀ h0.le h1 n)⟩

/-- **A coefficient that passes `close` is within the relative error of its target.** -/
theorem close_sound {c t : Scale} {tol : Rat} (h : close c t tol = true) :
    |c.val - t.val| ≤ (tol : ℝ) * |t.val| := by
  unfold close at h
  split_ifs at h with h1 h2
  · simp only [decide_eq_true_eq] at h
    have hq : ((ratAbs (c.q - t.q) : Rat) : ℝ) ≤ ((tol * ratAbs t.q : Rat) : ℝ) := by
      exact_mod_cast h
    rw [Rat.cast_mul, ratAbs_eq, ratAbs_eq, Rat.cast_sub] at hq
    have he : c.e = t.e := by simpa using h1
    unfold Scale.val
    rw [he, ← sub_mul, abs_mul, abs_mul, abs_of_pos (zpow_pos Real.pi_pos _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hq (zpow_pos Real.pi_pos _).le
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
    obtain ⟨hq0, hb⟩ := h
    have he : c.e = 0 := by simpa using h2
    obtain ⟨plo, phi⟩ := piPow_mem t.e
    set lo := (((piPow t.e).1 : Rat) : ℝ)
    set hi := (((piPow t.e).2 : Rat) : ℝ)
    set a := (t.q : ℝ) * lo
    set b := (t.q : ℝ) * hi
    have hb' : max |(c.q : ℝ) - a| |(c.q : ℝ) - b| ≤ (tol : ℝ) * min |a| |b| := by
      have := (Rat.cast_le (K := ℝ)).2 hb
      simp only [Rat.cast_max, Rat.cast_min, Rat.cast_mul, ratAbs_eq, Rat.cast_sub] at this
      exact this
    have hcv : c.val = c.q := by simp [Scale.val, he]
    have htv : t.val = t.q * π ^ t.e := rfl
    rw [hcv, htv]
    have hlo : 0 < lo := by
      unfold lo piPow
      split_ifs
      · push_cast; exact pow_pos piLo_pos _
      · push_cast; exact inv_pos.2 (pow_pos (by linarith [piLo_pos, piLo_lt, lt_piHi]) _)
    have hhi : 0 < hi := lt_of_lt_of_le hlo (plo.trans phi)
    have hqne : (t.q : ℝ) ≠ 0 := by exact_mod_cast hq0
    have hP := lt_of_lt_of_le hlo plo
    -- |c − T| ≤ max |c − a| |c − b|, and |T| ≥ min |a| |b|
    have hmax : |(c.q : ℝ) - t.q * π ^ t.e| ≤ max |(c.q : ℝ) - a| |(c.q : ℝ) - b| := by
      rcases le_or_gt 0 (t.q : ℝ) with hq | hq
      · rw [max_comm]
        exact abs_le_max_abs_abs (sub_le_sub_left (mul_le_mul_of_nonneg_left phi hq) _)
          (sub_le_sub_left (mul_le_mul_of_nonneg_left plo hq) _)
      · exact abs_le_max_abs_abs (sub_le_sub_left (mul_le_mul_of_nonpos_left plo hq.le) _)
          (sub_le_sub_left (mul_le_mul_of_nonpos_left phi hq.le) _)
    have hmin : min |a| |b| ≤ |(t.q : ℝ) * π ^ t.e| := by
      refine (min_le_left _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hlo, abs_of_pos hP]
      exact mul_le_mul_of_nonneg_left plo (abs_nonneg _)
    have hmpos : 0 < min |a| |b| := lt_min (abs_pos.2 (mul_ne_zero hqne hlo.ne'))
      (abs_pos.2 (mul_ne_zero hqne hhi.ne'))
    have htol : (0 : ℝ) ≤ tol := by
      by_contra hneg
      push Not at hneg
      have : (tol : ℝ) * min |a| |b| < 0 := mul_neg_of_neg_of_pos hneg hmpos
      linarith [le_max_left |(c.q : ℝ) - a| |(c.q : ℝ) - b|, abs_nonneg ((c.q : ℝ) - a)]
    calc |(c.q : ℝ) - t.q * π ^ t.e| ≤ max |(c.q : ℝ) - a| |(c.q : ℝ) - b| := hmax
      _ ≤ tol * min |a| |b| := hb'
      _ ≤ tol * |(t.q : ℝ) * π ^ t.e| := mul_le_mul_of_nonneg_left hmin htol

/-- Equal dimensions have equal exponents of every base unit. -/
theorem Dims.eq_sound {a b : Dims} (h : Dims.eq a b = true) (i : Nat) :
    a.getD i 0 = b.getD i 0 := by
  unfold Dims.eq at h
  by_cases hi : i < max a.size b.size
  · have := List.all_eq_true.1 h i (List.mem_range.2 hi)
    simpa using this
  · push Not at hi
    simp only [Array.getD_eq_getD_getElem?]
    rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]

/-- **If a term passes, the code computes the physical term.** For all numbers `xᵢ` of the
factors (in their units), the code's term `c · Π xᵢ^pᵢ`, times the size of the left side's unit,
is the physical term `k · Π (xᵢ sᵢ)^pᵢ` in coherent SI units, within the relative error allowed
(exactly, when it is 0); and the dimensions of the two sides agree. -/
theorem Term.physical {t : Term} {s : Scale} {d : Dims} (h : t.ok s d = true) (hs : s.q ≠ 0)
    (l : List (Factor × ℝ)) (hl : l.map Prod.fst = t.factors) :
    (∀ i, (t.kd.add (sumDims t.factors)).getD i 0 = d.getD i 0) ∧
    |t.coef.val * (l.map fun fx => fx.2 ^ fx.1.p).prod * s.val -
        t.k.val * (l.map fun fx => (fx.2 * fx.1.s.val) ^ fx.1.p).prod| ≤
      (t.tol : ℝ) * |t.k.val * (l.map fun fx => (fx.2 * fx.1.s.val) ^ fx.1.p).prod| := by
  simp only [Term.ok, Bool.and_eq_true] at h
  refine ⟨Dims.eq_sound h.1, ?_⟩
  have hc := close_sound h.2
  set N := (l.map fun fx => fx.2 ^ fx.1.p).prod
  have hS : (l.map fun fx => (fx.2 * fx.1.s.val) ^ fx.1.p).prod =
      N * (prodScale t.factors).val := by
    rw [val_prodScale, ← hl, List.map_map]
    simp only [N, mul_zpow]
    rw [← List.prod_map_mul]
    rfl
  have hsv : s.val ≠ 0 := by
    unfold Scale.val
    exact mul_ne_zero (by exact_mod_cast hs) (zpow_ne_zero _ Real.pi_ne_zero)
  have ht : (t.target s).val * s.val * N = t.k.val * (N * (prodScale t.factors).val) := by
    simp only [Term.target, Scale.val_mul, Scale.val_inv]
    field_simp
  rw [hS, ← ht]
  have e1 : t.coef.val * N * s.val - (t.target s).val * s.val * N =
      (t.coef.val - (t.target s).val) * (s.val * N) := by ring
  have e2 : (t.target s).val * s.val * N = (t.target s).val * (s.val * N) := by ring
  rw [e1, e2, abs_mul (_ - _), abs_mul ((t.target s).val), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)

/-- **If a conversion passes, the two numbers stand for the same physical value**: for every
number `x`, what the code computes, read in its unit, is `x` read in the first unit, within the
relative error allowed (exactly, when it is 0). -/
theorem Conversion.physical {c : Conversion} (h : c.ok = true) (x : ℝ) :
    (∀ i, c.df.getD i 0 = c.dt.getD i 0) ∧
    |(c.coef.val * x + c.offset) * c.st.val + c.ot - (x * c.sf.val + c.of)| ≤
      (c.tol : ℝ) * (|x * c.sf.val| + |(c.of : ℝ) - c.ot|) := by
  simp only [Conversion.ok, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hd, hq⟩, he⟩, hc⟩, ho⟩ := h
  refine ⟨Dims.eq_sound hd, ?_⟩
  have coef := close_sound hc
  have st0 : c.st.val ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hq) (zpow_ne_zero _ Real.pi_ne_zero)
  have offset : |(c.offset : ℝ) - c.shift| ≤ (c.tol : ℝ) * |(c.shift : ℝ)| := by
    have := (Rat.cast_le (K := ℝ)).2 ho
    rwa [Rat.cast_mul, ratAbs_eq, ratAbs_eq, Rat.cast_sub] at this
  have back : (c.shift : ℝ) * c.st.val = c.of - c.ot := by
    rcases he with he | he
    · simp [Conversion.shift, he]
    · have : c.st.val = c.st.q := by simp [Scale.val, he]
      rw [this, Conversion.shift]
      push_cast
      field_simp
  set T := (c.sf.mul c.st.inv).val
  have hT : T * c.st.val = c.sf.val := by
    simp only [T, Scale.val_mul, Scale.val_inv]
    field_simp
  have split : (c.coef.val * x + c.offset) * c.st.val + c.ot - (x * c.sf.val + c.of) =
      (c.coef.val - T) * (x * c.st.val) + ((c.offset : ℝ) - c.shift) * c.st.val := by
    linear_combination x * hT + back
  have a : |(c.coef.val - T) * (x * c.st.val)| ≤ (c.tol : ℝ) * |x * c.sf.val| := by
    rw [abs_mul]
    refine le_trans (mul_le_mul_of_nonneg_right coef (abs_nonneg _)) (le_of_eq ?_)
    rw [mul_assoc, ← abs_mul, ← hT]
    ring_nf
  have b : |((c.offset : ℝ) - c.shift) * c.st.val| ≤ (c.tol : ℝ) * |(c.of : ℝ) - c.ot| := by
    rw [abs_mul]
    refine le_trans (mul_le_mul_of_nonneg_right offset (abs_nonneg _)) (le_of_eq ?_)
    rw [mul_assoc, ← abs_mul, back]
  rw [split, mul_add]
  exact le_trans (abs_add_le _ _) (add_le_add a b)

end UnitCheck

end Englib
