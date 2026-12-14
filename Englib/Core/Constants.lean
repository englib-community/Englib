/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Physlib.Units.Constants
public import Englib.Core.Elementary.Trig
public import Mathlib.Tactic.NormNum

/-!
# Physical constants with exact values

Since 2019 the SI is defined by fixing the numerical values of seven constants, which therefore
have **no uncertainty**. They are exact decimals, so they are exact fractions here, in SI units,
and a checker can use them without rounding. A certificate does not repeat them.

## Main definitions

* `Constants.caesium`, `Constants.speedOfLight`, `Constants.planck`,
  `Constants.elementaryCharge`, `Constants.boltzmann`, `Constants.avogadro`,
  `Constants.luminousEfficacy`: the seven defining constants of the SI.
* `Constants.faraday`, `Constants.molarGas`: products of defining constants, so exact too.
* `Constants.standardGravity`: the conventional standard acceleration due to gravity.
* `Constants.stefanBoltzmann`: `2 π⁵ k⁴ / (15 h³ c²)`, exact but irrational, over `ℝ`;
  `Constants.stefanLo`, `Constants.stefanHi`: fractions on either side of it.

## Main statements

* `Constants.speedOfLight_eq`, `Constants.boltzmann_eq`: the same values as Physlib's
  `speedOfLight` and `boltzmannConstant` in SI units.
* `Constants.stefanLo_lt`, `Constants.stefanBoltzmann_lt`: the bounds of `σ`.
* `Constants.codata_lt_stefanBoltzmann`: the CODATA value `5.670 374 419 × 10⁻⁸`, rounded, is
  below the exact `σ`, so it must not be used for an upper bound.

## Implementation notes

Source read: BIPM, *The International System of Units (SI)*, 9th edition (2019), version 4.01
(June 2026), <https://doi.org/10.59161/AUEZ1291>, licence CC BY 4.0. The defining constants are
in section 2.2, Table 1 (p. 124), which states that their numerical values have no uncertainty.
Standard gravity is the declaration of the 3rd CGPM (1901), Appendix 1 (p. 154):
`980.665 cm/s²`. It is a **convention**, not the gravity at a site: a design that depends on the
local value takes it as an input.

The Faraday constant `N_A e` and the molar gas constant `N_A k` are not listed in the brochure;
they are defined here as those products, which makes them exact. Physlib has the speed of light
and the Boltzmann constant as dimensionful quantities over `ℝ`; these values agree with them.
Its Planck constant is computed from a rounded `ℏ`, so the exact `h` is defined here. Models fitted
with older, rounded constants (the NASA polynomials, IAPWS-IF97) keep the value they were fitted
with, in their own modules.

The Stefan–Boltzmann constant follows from the defining constants and `π` (Planck's law); it is
exact but irrational, so a checker uses `stefanLo` or `stefanHi`, whichever keeps its claim
sound, and its theorem is about the exact `σ`. The formula agrees with the CODATA 2022 value,
`5.670 374 419... × 10⁻⁸ W m⁻² K⁻⁴`, exact (NIST, physics.nist.gov/cgi-bin/cuu/Value?sigma, read
on 14 December 2026): `stefanLo` and `stefanHi` both start with these digits.

## Tags

physical constants, SI, defining constants, Planck constant, Boltzmann constant, Faraday constant

## Summary

- Listed as: `Core.Constants`
- Contents: the seven defining constants of the SI, Faraday and molar gas constants, standard
  gravity, all exact fractions; the Stefan–Boltzmann constant with exact bounds
- Results: agreement with Physlib's constants
-/

@[expose] public section

namespace Englib

namespace Constants

/-- Hyperfine transition frequency of caesium 133, `Δν_Cs = 9 192 631 770 Hz`, exact. -/
def caesium : ℚ := 9192631770

/-- Speed of light in vacuum, `c = 299 792 458 m/s`, exact. -/
def speedOfLight : ℚ := 299792458

/-- Planck constant, `h = 6.626 070 15 × 10⁻³⁴ J s`, exact. -/
def planck : ℚ := 662607015 / 10 ^ 42

/-- Elementary charge, `e = 1.602 176 634 × 10⁻¹⁹ C`, exact. -/
def elementaryCharge : ℚ := 1602176634 / 10 ^ 28

/-- Boltzmann constant, `k = 1.380 649 × 10⁻²³ J/K`, exact. -/
def boltzmann : ℚ := 1380649 / 10 ^ 29

/-- Avogadro constant, `N_A = 6.022 140 76 × 10²³ 1/mol`, exact. -/
def avogadro : ℚ := 602214076 * 10 ^ 15

/-- Luminous efficacy of monochromatic radiation of frequency `540 × 10¹² Hz`,
`K_cd = 683 lm/W`, exact. -/
def luminousEfficacy : ℚ := 683

/-- Faraday constant `F = N_A e` (C/mol): exact, as a product of defining constants. About
`96 485.33 C/mol`. -/
def faraday : ℚ := avogadro * elementaryCharge

/-- Molar gas constant `R = N_A k` (J/(mol K)): exact, as a product of defining constants. About
`8.314 46 J/(mol K)`. -/
def molarGas : ℚ := avogadro * boltzmann

/-- Standard acceleration due to gravity, `g_n = 9.806 65 m/s²` (3rd CGPM, 1901). A convention,
not the gravity at a site. -/
def standardGravity : ℚ := 980665 / 100000

/-- The Faraday constant is `96 485.332 123 310 018 4 C/mol`. -/
theorem faraday_eq : faraday = 964853321233100184 / 10 ^ 13 := by
  unfold faraday avogadro elementaryCharge; norm_num

/-- The molar gas constant is `8.314 462 618 153 24 J/(mol K)`. -/
theorem molarGas_eq : molarGas = 831446261815324 / 10 ^ 14 := by
  unfold molarGas avogadro boltzmann; norm_num

/-- The defining constants and the products above are positive. -/
theorem pos : 0 < speedOfLight ∧ 0 < planck ∧ 0 < elementaryCharge ∧ 0 < boltzmann ∧
    0 < avogadro ∧ 0 < faraday ∧ 0 < molarGas ∧ 0 < standardGravity := by
  simp only [faraday, molarGas]
  unfold speedOfLight planck elementaryCharge boltzmann avogadro standardGravity
  norm_num

/-- **The same speed of light as Physlib**, in SI units. -/
theorem speedOfLight_eq : (speedOfLight : ℝ) = (_root_.speedOfLight LTMCTUnitChoices.SI).val := by
  simp [speedOfLight]

/-- **The same Boltzmann constant as Physlib**, in SI units. -/
theorem boltzmann_eq :
    (boltzmann : ℝ) = (_root_.boltzmannConstant LTMCTUnitChoices.SI).val := by
  simp [boltzmann]
  norm_num

/-- Stefan–Boltzmann constant `σ = 2 π⁵ k⁴ / (15 h³ c²)` (W m⁻² K⁻⁴), exact. About
`5.670 374 419 × 10⁻⁸`. -/
noncomputable def stefanBoltzmann : ℝ :=
  2 * Real.pi ^ 5 * boltzmann ^ 4 / (15 * planck ^ 3 * speedOfLight ^ 2)

/-- A fraction below `σ`, from a lower bound of `π`. -/
def stefanLo : ℚ :=
  2 * TrigBounds.piLo ^ 5 * boltzmann ^ 4 / (15 * planck ^ 3 * speedOfLight ^ 2)

/-- A fraction above `σ`, from an upper bound of `π`. -/
def stefanHi : ℚ :=
  2 * TrigBounds.piHi ^ 5 * boltzmann ^ 4 / (15 * planck ^ 3 * speedOfLight ^ 2)

/-- The factor of `π⁵` in `σ` is positive. -/
lemma stefan_factor_pos :
    (0 : ℝ) < 2 * (boltzmann : ℝ) ^ 4 / (15 * (planck : ℝ) ^ 3 * (speedOfLight : ℝ) ^ 2) := by
  have hk : (0 : ℝ) < boltzmann := by exact_mod_cast pos.2.2.2.1
  have hh : (0 : ℝ) < planck := by exact_mod_cast pos.2.1
  have hc : (0 : ℝ) < speedOfLight := by exact_mod_cast pos.1
  positivity

/-- **`stefanLo` is below `σ`.** -/
theorem stefanLo_lt : (stefanLo : ℝ) < stefanBoltzmann := by
  have h0 : (0 : ℝ) ≤ TrigBounds.piLo := by
    exact_mod_cast (show (0 : ℚ) ≤ TrigBounds.piLo by unfold TrigBounds.piLo; norm_num)
  have h5 := pow_lt_pow_left₀ TrigBounds.piLo_lt h0 (by norm_num : (5 : ℕ) ≠ 0)
  calc (stefanLo : ℝ)
      = 2 * (boltzmann : ℝ) ^ 4 / (15 * (planck : ℝ) ^ 3 * (speedOfLight : ℝ) ^ 2) *
          (TrigBounds.piLo : ℝ) ^ 5 := by unfold stefanLo; push_cast; ring
    _ < 2 * (boltzmann : ℝ) ^ 4 / (15 * (planck : ℝ) ^ 3 * (speedOfLight : ℝ) ^ 2) *
          Real.pi ^ 5 := mul_lt_mul_of_pos_left h5 stefan_factor_pos
    _ = stefanBoltzmann := by unfold stefanBoltzmann; ring

/-- **`stefanHi` is above `σ`.** -/
theorem stefanBoltzmann_lt : stefanBoltzmann < stefanHi := by
  have h5 := pow_lt_pow_left₀ TrigBounds.lt_piHi Real.pi_pos.le (by norm_num : (5 : ℕ) ≠ 0)
  calc stefanBoltzmann
      = 2 * (boltzmann : ℝ) ^ 4 / (15 * (planck : ℝ) ^ 3 * (speedOfLight : ℝ) ^ 2) *
          Real.pi ^ 5 := by unfold stefanBoltzmann; ring
    _ < 2 * (boltzmann : ℝ) ^ 4 / (15 * (planck : ℝ) ^ 3 * (speedOfLight : ℝ) ^ 2) *
          (TrigBounds.piHi : ℝ) ^ 5 := mul_lt_mul_of_pos_left h5 stefan_factor_pos
    _ = stefanHi := by unfold stefanHi; push_cast; ring

/-- `σ` is positive. -/
theorem stefanBoltzmann_pos : 0 < stefanBoltzmann := by
  unfold stefanBoltzmann
  have := stefan_factor_pos
  have hp := Real.pi_pos
  have e : 2 * Real.pi ^ 5 * (boltzmann : ℝ) ^ 4 / (15 * planck ^ 3 * speedOfLight ^ 2) =
      2 * (boltzmann : ℝ) ^ 4 / (15 * (planck : ℝ) ^ 3 * (speedOfLight : ℝ) ^ 2) * Real.pi ^ 5 := by
    ring
  rw [e]
  positivity

/-- **The rounded CODATA value is below `σ`**: it gives lower bounds only. -/
theorem codata_lt_stefanBoltzmann : ((5670374419 / 10 ^ 17 : ℚ) : ℝ) < stefanBoltzmann := by
  have h : (5670374419 / 10 ^ 17 : ℚ) < stefanLo := by
    unfold stefanLo TrigBounds.piLo boltzmann planck speedOfLight; norm_num
  exact (by exact_mod_cast h : ((5670374419 / 10 ^ 17 : ℚ) : ℝ) < stefanLo).trans stefanLo_lt

end Constants

end Englib
