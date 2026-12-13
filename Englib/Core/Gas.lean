/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Elementary.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Ideal gases with heat capacities that change with temperature (NASA polynomials)

The heat capacity of a gas grows with temperature: air takes about 15% more heat per kelvin at
1000 K than at room temperature. The NASA Glenn coefficients (McBride, Zehe and Gordon, NASA
TP-2002-211556, 2002, Equations 1 to 3) give, for each gas and each temperature range, seven
coefficients `a₁ … a₇` and two constants `b₁`, `b₂`:

* `c_p/R = a₁ T⁻² + a₂ T⁻¹ + a₃ + a₄ T + a₅ T² + a₆ T³ + a₇ T⁴`;
* `H/R = −a₁ T⁻¹ + a₂ ln T + a₃ T + a₄ T²/2 + a₅ T³/3 + a₆ T⁴/4 + a₇ T⁵/5 + b₁`;
* `S°/R = −a₁ T⁻²/2 − a₂ T⁻¹ + a₃ ln T + a₄ T + a₅ T²/2 + a₆ T³/3 + a₇ T⁴/4 + b₂`,

molar, at the standard pressure `p° = 1 bar`, `T` in kelvin. This module proves that `H` is
the antiderivative of `c_p` (`hasDerivAt_h`) and `S°` that of `c_p/T` (`hasDerivAt_s`): so a
change of enthalpy is the heat a gas takes at constant pressure, and a change of entropy follows
the second law. It gives exact rational bounds of `H` and `S°` at a rational temperature (the
logarithm through `Core.Elementary.Log`), and the properties of ideal mixtures.

## Main definitions

* `Gas.Nasa7`: the coefficients of one temperature range.
* `Gas.Nasa7.cpR`, `hR`, `sR`: `c_p/R`, `H/R` (kelvin), `S°/R` (real functions of `T`).
* `Gas.Nasa7.hRLo`, `hRHi`, `sRLo`, `sRHi`: exact bounds at a rational temperature.
* `Gas.mixHR`, `Gas.mixSR`: an ideal mixture (mole fractions, partial pressures).

## Main statements

* `Gas.Nasa7.hasDerivAt_h`: **`d(H/R)/dT = c_p/R`**.
* `Gas.Nasa7.hasDerivAt_s`: **`d(S°/R)/dT = c_p/(R T)`**.
* `Gas.Nasa7.hR_mem`, `Gas.Nasa7.sR_mem`: the bounds hold.
* `Gas.mixSR_eq`: the entropy of an ideal mixture.

## Implementation notes

Ideal gas: no interaction between molecules, valid at low pressure (the closer to its boiling
point, the worse). Each set of coefficients holds only in its temperature range; a checker must
refuse a temperature outside it (`Gas.Nasa7.InRange`). The coefficients are data
(`Englib.Core.Gas.Nasa`, read from the report), not part of this model.

## Tags

ideal gas, heat capacity, enthalpy, entropy, NASA polynomials, mixture

## Summary

- Contents: ideal gases with heat capacities that change with temperature (NASA Glenn
  polynomials); ideal mixtures
- Results: **enthalpy is the antiderivative of the heat capacity, entropy that of `c_p/T`**;
  exact bounds at any rational temperature
-/

@[expose] public section

namespace Englib

namespace Gas

open Real

/-- The NASA coefficients of one gas over one temperature range `[tlo, thi]` (kelvin):
`c_p/R = a₁ T⁻² + a₂ T⁻¹ + a₃ + a₄ T + a₅ T² + a₆ T³ + a₇ T⁴`, with the integration constants
`b₁` (enthalpy) and `b₂` (entropy). -/
structure Nasa7 where
  /-- Lowest temperature of the range, K. -/
  tlo : ℚ
  /-- Highest temperature of the range, K. -/
  thi : ℚ
  /-- Coefficient of `T⁻²`. -/
  a1 : ℚ
  /-- Coefficient of `T⁻¹`. -/
  a2 : ℚ
  /-- Constant term. -/
  a3 : ℚ
  /-- Coefficient of `T`. -/
  a4 : ℚ
  /-- Coefficient of `T²`. -/
  a5 : ℚ
  /-- Coefficient of `T³`. -/
  a6 : ℚ
  /-- Coefficient of `T⁴`. -/
  a7 : ℚ
  /-- Integration constant of the enthalpy. -/
  b1 : ℚ
  /-- Integration constant of the entropy. -/
  b2 : ℚ
  deriving Repr

namespace Nasa7

variable (c : Nasa7)

/-- The temperature is in the range of the coefficients. -/
def InRange (T : ℚ) : Prop := 0 < c.tlo ∧ c.tlo ≤ T ∧ T ≤ c.thi

instance (T : ℚ) : Decidable (c.InRange T) := by unfold InRange; infer_instance

/-- `c_p/R` at the temperature `T`. -/
noncomputable def cpR (T : ℝ) : ℝ :=
  c.a1 / T ^ 2 + c.a2 / T + c.a3 + c.a4 * T + c.a5 * T ^ 2 + c.a6 * T ^ 3 + c.a7 * T ^ 4

/-- `c_p/R` at a rational temperature, exactly. -/
def cpRQ (T : ℚ) : ℚ :=
  c.a1 / T ^ 2 + c.a2 / T + c.a3 + c.a4 * T + c.a5 * T ^ 2 + c.a6 * T ^ 3 + c.a7 * T ^ 4

theorem cpR_cast (T : ℚ) : c.cpR T = c.cpRQ T := by
  simp only [cpR, cpRQ]; push_cast; ring

/-- The part of `H/R` without the logarithm. -/
def hRPoly (T : ℚ) : ℚ :=
  -c.a1 / T + c.a3 * T + c.a4 * T ^ 2 / 2 + c.a5 * T ^ 3 / 3 + c.a6 * T ^ 4 / 4 +
    c.a7 * T ^ 5 / 5 + c.b1

/-- `H/R` at the temperature `T`, in kelvin (`H` in J/mol is `R` times this). -/
noncomputable def hR (T : ℝ) : ℝ :=
  -c.a1 / T + c.a2 * Real.log T + c.a3 * T + c.a4 * T ^ 2 / 2 + c.a5 * T ^ 3 / 3 +
    c.a6 * T ^ 4 / 4 + c.a7 * T ^ 5 / 5 + c.b1

/-- The part of `S°/R` without the logarithm. -/
def sRPoly (T : ℚ) : ℚ :=
  -c.a1 / (2 * T ^ 2) - c.a2 / T + c.a4 * T + c.a5 * T ^ 2 / 2 + c.a6 * T ^ 3 / 3 +
    c.a7 * T ^ 4 / 4 + c.b2

/-- `S°/R` at the temperature `T` and the standard pressure. -/
noncomputable def sR (T : ℝ) : ℝ :=
  -c.a1 / (2 * T ^ 2) - c.a2 / T + c.a3 * Real.log T + c.a4 * T + c.a5 * T ^ 2 / 2 +
    c.a6 * T ^ 3 / 3 + c.a7 * T ^ 4 / 4 + c.b2

/-- **`d(H/R)/dT = c_p/R`**: the enthalpy is the antiderivative of the heat capacity. -/
theorem hasDerivAt_h {T : ℝ} (hT : 0 < T) : HasDerivAt c.hR (c.cpR T) T := by
  have h0 : T ≠ 0 := hT.ne'
  have d1 : HasDerivAt (fun t : ℝ => -(c.a1 : ℝ) / t) ((c.a1 : ℝ) / T ^ 2) T := by
    have := (hasDerivAt_inv h0).const_mul (-(c.a1 : ℝ))
    convert this using 1
    · funext t; simp [div_eq_mul_inv]
    · field_simp
  have d2 : HasDerivAt (fun t : ℝ => (c.a2 : ℝ) * Real.log t) ((c.a2 : ℝ) / T) T := by
    have := (Real.hasDerivAt_log h0).const_mul (c.a2 : ℝ)
    simpa [div_eq_mul_inv] using this
  have dp : ∀ (a : ℝ) (k : ℕ), HasDerivAt (fun t : ℝ => a * t ^ (k + 1) / (k + 1))
      (a * T ^ k) T := by
    intro a k
    have := ((hasDerivAt_pow (k + 1) T).const_mul a).div_const ((k : ℝ) + 1)
    convert this using 1
    push_cast
    field_simp
  have := ((((((d1.add d2).add ((hasDerivAt_id T).const_mul (c.a3 : ℝ))).add (dp c.a4 1)).add
    (dp c.a5 2)).add (dp c.a6 3)).add (dp c.a7 4)).add_const (c.b1 : ℝ)
  convert this using 1
  · funext t; simp only [hR, id, Pi.add_apply]; ring
  · simp only [cpR]; ring

/-- **`d(S°/R)/dT = c_p/(R T)`**: the entropy grows with the heat taken over the temperature. -/
theorem hasDerivAt_s {T : ℝ} (hT : 0 < T) : HasDerivAt c.sR (c.cpR T / T) T := by
  have h0 : T ≠ 0 := hT.ne'
  have d1 : HasDerivAt (fun t : ℝ => -(c.a1 : ℝ) / (2 * t ^ 2)) ((c.a1 : ℝ) / T ^ 3) T := by
    have := ((hasDerivAt_pow 2 T).inv (pow_ne_zero 2 h0)).const_mul (-(c.a1 : ℝ) / 2)
    convert this using 1
    · funext t; simp only [Pi.inv_apply]; field_simp
    · field_simp; ring
  have d2 : HasDerivAt (fun t : ℝ => -(c.a2 : ℝ) / t) ((c.a2 : ℝ) / T ^ 2) T := by
    have := (hasDerivAt_inv h0).const_mul (-(c.a2 : ℝ))
    convert this using 1
    · funext t; simp [div_eq_mul_inv]
    · field_simp
  have d3 : HasDerivAt (fun t : ℝ => (c.a3 : ℝ) * Real.log t) ((c.a3 : ℝ) / T) T := by
    have := (Real.hasDerivAt_log h0).const_mul (c.a3 : ℝ)
    simpa [div_eq_mul_inv] using this
  have dp : ∀ (a : ℝ) (k : ℕ), HasDerivAt (fun t : ℝ => a * t ^ (k + 1) / (k + 1))
      (a * T ^ k) T := by
    intro a k
    have := ((hasDerivAt_pow (k + 1) T).const_mul a).div_const ((k : ℝ) + 1)
    convert this using 1
    push_cast
    field_simp
  have := ((((((d1.add d2).add d3).add ((hasDerivAt_id T).const_mul (c.a4 : ℝ))).add
    (dp c.a5 1)).add (dp c.a6 2)).add (dp c.a7 3)).add_const (c.b2 : ℝ)
  convert this using 1
  · funext t; simp only [sR, id, Pi.add_apply]; ring
  · simp only [cpR]; field_simp

/-- `a · [lo, hi]`, as an interval. -/
def scaleLo (a lo hi : ℚ) : ℚ := if 0 ≤ a then a * lo else a * hi

/-- `a · [lo, hi]`, as an interval. -/
def scaleHi (a lo hi : ℚ) : ℚ := if 0 ≤ a then a * hi else a * lo

lemma scale_mem {a lo hi : ℚ} {y : ℝ} (h1 : (lo : ℝ) ≤ y) (h2 : y ≤ hi) :
    (scaleLo a lo hi : ℝ) ≤ a * y ∧ a * y ≤ scaleHi a lo hi := by
  unfold scaleLo scaleHi
  split_ifs with ha
  · have : (0 : ℝ) ≤ a := by exact_mod_cast ha
    push_cast
    exact ⟨mul_le_mul_of_nonneg_left h1 this, mul_le_mul_of_nonneg_left h2 this⟩
  · have : (a : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 ha).le
    push_cast
    exact ⟨mul_le_mul_of_nonpos_left h2 this, mul_le_mul_of_nonpos_left h1 this⟩

/-- The number of terms of the logarithm series used for the bounds. -/
def logTerms : ℕ := 60

/-- Lower bound of `H/R` at a rational temperature. -/
def hRLo (T : ℚ) : ℚ :=
  c.hRPoly T + scaleLo c.a2 (LogBounds.lo T (LogBounds.choose T) logTerms)
    (LogBounds.hi T (LogBounds.choose T) logTerms)

/-- Upper bound of `H/R` at a rational temperature. -/
def hRHi (T : ℚ) : ℚ :=
  c.hRPoly T + scaleHi c.a2 (LogBounds.lo T (LogBounds.choose T) logTerms)
    (LogBounds.hi T (LogBounds.choose T) logTerms)

/-- Lower bound of `S°/R` at a rational temperature. -/
def sRLo (T : ℚ) : ℚ :=
  c.sRPoly T + scaleLo c.a3 (LogBounds.lo T (LogBounds.choose T) logTerms)
    (LogBounds.hi T (LogBounds.choose T) logTerms)

/-- Upper bound of `S°/R` at a rational temperature. -/
def sRHi (T : ℚ) : ℚ :=
  c.sRPoly T + scaleHi c.a3 (LogBounds.lo T (LogBounds.choose T) logTerms)
    (LogBounds.hi T (LogBounds.choose T) logTerms)

/-- The logarithm bounds can be used at `T`. -/
def LogOk (T : ℚ) : Prop := LogBounds.Ok T (LogBounds.choose T)

instance (T : ℚ) : Decidable (LogOk T) := by unfold LogOk LogBounds.Ok; infer_instance

/-- **The bounds of `H/R` hold.** -/
theorem hR_mem {T : ℚ} (h : LogOk T) : (c.hRLo T : ℝ) ≤ c.hR T ∧ c.hR T ≤ c.hRHi T := by
  obtain ⟨l1, l2⟩ := LogBounds.mem h logTerms
  obtain ⟨s1, s2⟩ := scale_mem (a := c.a2) l1 l2
  have e : c.hR T = (c.hRPoly T : ℝ) + c.a2 * Real.log T := by
    simp only [hR, hRPoly]; push_cast; ring
  rw [e]
  simp only [hRLo, hRHi]
  push_cast
  constructor <;> linarith

/-- **The bounds of `S°/R` hold.** -/
theorem sR_mem {T : ℚ} (h : LogOk T) : (c.sRLo T : ℝ) ≤ c.sR T ∧ c.sR T ≤ c.sRHi T := by
  obtain ⟨l1, l2⟩ := LogBounds.mem h logTerms
  obtain ⟨s1, s2⟩ := scale_mem (a := c.a3) l1 l2
  have e : c.sR T = (c.sRPoly T : ℝ) + c.a3 * Real.log T := by
    simp only [sR, sRPoly]; push_cast; ring
  rw [e]
  simp only [sRLo, sRHi]
  push_cast
  constructor <;> linarith

end Nasa7

/-! ### Ideal mixtures -/

/-- `H/R` of an ideal mixture with mole fractions `y`, the sum of its parts. -/
noncomputable def mixHR {n : ℕ} (y : Fin n → ℝ) (h : Fin n → ℝ) : ℝ := ∑ i, y i * h i

/-- `S/R` of an ideal mixture at the pressure `p` (in units of the standard pressure): each gas
at its partial pressure `yᵢ p`, `S/R = Σ yᵢ (S°ᵢ/R − ln (yᵢ p))`, over the gases present. -/
noncomputable def mixSR {n : ℕ} (y : Fin n → ℝ) (s : Fin n → ℝ) (p : ℝ) : ℝ :=
  ∑ i, y i * (s i - Real.log (y i * p))

/-- **The entropy of an ideal mixture**: the entropies of its parts at the mixture's pressure,
plus the entropy of mixing `−Σ yᵢ ln yᵢ`, when the fractions are positive and add up to 1. -/
theorem mixSR_eq {n : ℕ} {y : Fin n → ℝ} (hy : ∀ i, 0 < y i) (h1 : ∑ i, y i = 1)
    (s : Fin n → ℝ) {p : ℝ} (hp : 0 < p) :
    mixSR y s p = ∑ i, y i * s i - Real.log p - ∑ i, y i * Real.log (y i) := by
  simp only [mixSR]
  have e : ∀ i, y i * (s i - Real.log (y i * p)) =
      y i * s i - y i * Real.log p - y i * Real.log (y i) := fun i => by
    rw [Real.log_mul (hy i).ne' hp.ne']; ring
  simp_rw [e, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul]

end Gas

end Englib
