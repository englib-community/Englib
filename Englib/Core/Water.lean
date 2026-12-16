/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Water.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Water and steam (IAPWS-IF97, regions 1, 2 and 4)

Properties of liquid water and of steam, from the formulas of the international industrial standard:

IAPWS R7-97(2012), *Revised Release on the IAPWS Industrial Formulation 1997 for the Thermodynamic
Properties of Water and Steam*, International Association for the Properties of Water and Steam,
August 2007, <http://www.iapws.org>. Coefficients from Tables 1, 2, 10, 11 and 34; equations (1),
(5), (7), (15) to (17), (29) and (30); ranges of validity from Sections 5, 6 and 8. Publication is
allowed with attribution to IAPWS. Every coefficient was copied from the release and checked
against all its test values (Tables 5, 15 and 35, and the point after Table 1): see
`Tests/Water.lean`.

## Main definitions

* `IF97.Liquid p T`: the point is in region 1 (liquid). `IF97.Steam p T`: it is in region 2.
* `IF97.Liquid.Check`, `IF97.Steam.Check`: exact checks, given a rational bound `b` of `p ^ (1/4)`.
* `IF97.volume1`, `IF97.enthalpy1`, `IF97.volume2`, `IF97.enthalpy2`: **only with a proof that the
  point is in the region**.

## Main statements

* `IF97.Liquid.Check.valid`, `IF97.Steam.Check.valid`: what the checks prove.
* `IF97.satBeta_le`, `IF97.le_satBeta`: which side of the saturation line, from rationals only.
* `IF97.Liquid.eq_of_steam`: the two regions meet only on the saturation line.

## Implementation notes

Units: pressure in MPa, temperature in K, volume in m³/kg, enthalpy in kJ/kg. The formulas use only
`+ - * /` and whole powers, so the values are **exact rationals**: no rounding error is added. The
formulas themselves differ from the best scientific values (IAPWS-95) by the small amounts given in
Section 12 of the release. Regions 3 and 5 (near the critical point, and above 1073.15 K) are not
included: their points are refused. Entropy needs a logarithm and is not included.

## Tags

water, steam, IAPWS-IF97, thermodynamic properties

## Summary

- Contents: water and steam (IAPWS-IF97, regions 1, 2, 4)
- Results: **values only with a proof that the point is in range**; exact saturation side
-/

@[expose] public section

namespace Englib

namespace IF97

/-! ### Region 1: liquid, Eq. (7) -/

/-! ### Region 2: steam, Eqs. (15) to (17) -/

/-! ### Region 4: the saturation line, Eqs. (29) and (30) -/

/-- Fourth root of the saturation pressure, Eq. (30). -/
noncomputable def satBeta (T : ℚ) : ℝ := 2 * coefC T / (-coefB T + √(disc T))

/-- **Saturation pressure** at the temperature `T`, Eq. (30), in MPa. -/
noncomputable def satPressure (T : ℚ) : ℝ := satBeta T ^ 4

/-- The denominator of Eq. (30) is positive. -/
lemma den_pos {T : ℚ} (h : SatOk T) : (0 : ℝ) < -coefB T + √(disc T) := by
  have hs := Real.sqrt_nonneg (disc T : ℝ)
  rcases h.2.1 with hB | hB
  · have : (coefB T : ℝ) < 0 := by exact_mod_cast hB
    linarith
  · have hB' : ((coefB T ^ 2 : ℚ) : ℝ) < disc T := by exact_mod_cast hB
    push_cast at hB'
    have : (coefB T : ℝ) < √(disc T) := Real.lt_sqrt_of_sq_lt hB'
    linarith

/-- The fourth root of the saturation pressure is not negative. -/
lemma satBeta_nonneg {T : ℚ} (h : SatOk T) : 0 ≤ satBeta T := by
  have : (0 : ℝ) ≤ coefC T := by exact_mod_cast h.2.2
  exact div_nonneg (by linarith) (den_pos h).le

/-- From `x² ≤ y²` and `0 ≤ y`: `x ≤ y`. -/
lemma le_of_sq_le_sq {x y : ℝ} (h : x ^ 2 ≤ y ^ 2) (hy : 0 ≤ y) : x ≤ y :=
  (abs_le_of_sq_le_sq' h hy).2

/-- **Liquid side**, from rationals only: `satBeta T ≤ b`. -/
theorem satBeta_le {T b : ℚ} (h : SatOk T) (hb : 0 ≤ b)
    (hc : 2 * coefC T + b * coefB T ≤ 0 ∨ (2 * coefC T + b * coefB T) ^ 2 ≤ b ^ 2 * disc T) :
    satBeta T ≤ b := by
  have hd := den_pos h
  have hD : (0 : ℝ) ≤ disc T := by exact_mod_cast h.1
  have hs := Real.sq_sqrt hD
  have hs0 := Real.sqrt_nonneg (disc T : ℝ)
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  rw [satBeta, div_le_iff₀ hd]
  have hbs : 0 ≤ (b : ℝ) * √(disc T) := mul_nonneg hb' hs0
  rcases hc with hc | hc
  · have hc' : ((2 * coefC T + b * coefB T : ℚ) : ℝ) ≤ 0 := by exact_mod_cast hc
    push_cast at hc'
    nlinarith
  · have hc' : ((2 * coefC T + b * coefB T : ℚ) : ℝ) ^ 2 ≤ ((b ^ 2 * disc T : ℚ) : ℝ) := by
      exact_mod_cast hc
    push_cast at hc'
    have e : (b : ℝ) ^ 2 * disc T = ((b : ℝ) * √(disc T)) ^ 2 := by rw [mul_pow, hs]
    rw [e] at hc'
    have := le_of_sq_le_sq hc' hbs
    nlinarith

/-- **Steam side**, from rationals only: `b ≤ satBeta T`. -/
theorem le_satBeta {T b : ℚ} (h : SatOk T) (hb : 0 ≤ b) (hc : 0 ≤ 2 * coefC T + b * coefB T)
    (hc2 : b ^ 2 * disc T ≤ (2 * coefC T + b * coefB T) ^ 2) : (b : ℝ) ≤ satBeta T := by
  have hd := den_pos h
  have hD : (0 : ℝ) ≤ disc T := by exact_mod_cast h.1
  have hs := Real.sq_sqrt hD
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  rw [satBeta, le_div_iff₀ hd]
  have hcr : ((2 * coefC T + b * coefB T : ℚ) : ℝ) ≥ 0 := by exact_mod_cast hc
  have hc' : ((b ^ 2 * disc T : ℚ) : ℝ) ≤ ((2 * coefC T + b * coefB T : ℚ) : ℝ) ^ 2 := by
    exact_mod_cast hc2
  push_cast at hc' hcr
  have e : (b : ℝ) ^ 2 * disc T = ((b : ℝ) * √(disc T)) ^ 2 := by rw [mul_pow, hs]
  rw [e] at hc'
  have := le_of_sq_le_sq hc' hcr
  nlinarith

/-! ### The regions -/

/-- **Region 1**, Section 5: `273.15 K ≤ T ≤ 623.15 K` and `p_s(T) ≤ p ≤ 100 MPa`. -/
def Liquid (p T : ℚ) : Prop :=
  27315 / 100 ≤ T ∧ T ≤ 62315 / 100 ∧ satPressure T ≤ p ∧ p ≤ 100

/-- **Region 2**, Section 6: steam up to the saturation line (to 623.15 K), the boundary B23 (to
863.15 K) or 100 MPa (to 1073.15 K). -/
def Steam (p T : ℚ) : Prop :=
  27315 / 100 ≤ T ∧ T ≤ 107315 / 100 ∧ 0 < p ∧
    (T ≤ 62315 / 100 → p ≤ satPressure T) ∧
    (62315 / 100 < T → T ≤ 86315 / 100 → p ≤ b23Pressure T) ∧ p ≤ 100

/-- **What the check of region 1 proves.** -/
theorem Liquid.Check.valid {p T b : ℚ} (h : Liquid.Check p T b) : Liquid p T := by
  obtain ⟨h1, h2, h3, hs, hb, h4, hc⟩ := h
  refine ⟨h1, h2, ?_, h3⟩
  have hb4 : ((b ^ 4 : ℚ) : ℝ) ≤ p := by exact_mod_cast h4
  push_cast at hb4
  exact (pow_le_pow_left₀ (satBeta_nonneg hs) (satBeta_le hs hb hc) 4).trans hb4

/-- **What the check of region 2 proves.** -/
theorem Steam.Check.valid {p T b : ℚ} (h : Steam.Check p T b) : Steam p T := by
  obtain ⟨h1, h2, h3, h4, hl, hm⟩ := h
  refine ⟨h1, h2, h3, fun hT => ?_, hm, h4⟩
  obtain ⟨hs, hb, hp, hc, hc2⟩ := hl hT
  have hp' : (p : ℝ) ≤ ((b ^ 4 : ℚ) : ℝ) := by exact_mod_cast hp
  push_cast at hp'
  exact hp'.trans (pow_le_pow_left₀ (by exact_mod_cast hb) (le_satBeta hs hb hc hc2) 4)

/-- **The regions meet only on the saturation line**: a point in both has `p = p_s(T)`. -/
theorem Liquid.eq_of_steam {p T : ℚ} (h1 : Liquid p T) (h2 : Steam p T) :
    (p : ℝ) = satPressure T :=
  le_antisymm (h2.2.2.2.1 h1.2.1) h1.2.2.1

/-! ### Properties, only inside the regions -/

/-- **Specific volume of liquid water**, m³/kg. Needs a proof that the point is in region 1. -/
def volume1 (p T : ℚ) (_ : Liquid p T) : ℚ := rawVolume1 p T

/-- **Specific enthalpy of liquid water**, kJ/kg. Needs a proof that the point is in region 1. -/
def enthalpy1 (p T : ℚ) (_ : Liquid p T) : ℚ := rawEnthalpy1 p T

/-- **Specific volume of steam**, m³/kg. Needs a proof that the point is in region 2. -/
def volume2 (p T : ℚ) (_ : Steam p T) : ℚ := rawVolume2 p T

/-- **Specific enthalpy of steam**, kJ/kg. Needs a proof that the point is in region 2. -/
def enthalpy2 (p T : ℚ) (_ : Steam p T) : ℚ := rawEnthalpy2 p T

end IF97

end Englib
