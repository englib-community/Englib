/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Elementary.Trig.Defs

/-!
# Physical constants with exact values: definitions

The definitions of `Englib.Core.Constants` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Constants

/-- Hyperfine transition frequency of caesium 133, `Δν_Cs = 9 192 631 770 Hz`, exact. -/
@[macro_inline] def caesium : Rat := 9192631770

/-- Speed of light in vacuum, `c = 299 792 458 m/s`, exact. -/
@[macro_inline] def speedOfLight : Rat := 299792458

/-- Planck constant, `h = 6.626 070 15 × 10⁻³⁴ J s`, exact. -/
@[macro_inline] def planck : Rat := 662607015 / 10 ^ 42

/-- Elementary charge, `e = 1.602 176 634 × 10⁻¹⁹ C`, exact. -/
@[macro_inline] def elementaryCharge : Rat := 1602176634 / 10 ^ 28

/-- Boltzmann constant, `k = 1.380 649 × 10⁻²³ J/K`, exact. -/
@[macro_inline] def boltzmann : Rat := 1380649 / 10 ^ 29

/-- Avogadro constant, `N_A = 6.022 140 76 × 10²³ 1/mol`, exact. -/
@[macro_inline] def avogadro : Rat := 602214076 * 10 ^ 15

/-- Luminous efficacy of monochromatic radiation of frequency `540 × 10¹² Hz`,
`K_cd = 683 lm/W`, exact. -/
@[macro_inline] def luminousEfficacy : Rat := 683

/-- Faraday constant `F = N_A e` (C/mol): exact, as a product of defining constants. About
`96 485.33 C/mol`. -/
@[macro_inline] def faraday : Rat := avogadro * elementaryCharge

/-- Molar gas constant `R = N_A k` (J/(mol K)): exact, as a product of defining constants. About
`8.314 46 J/(mol K)`. -/
@[macro_inline] def molarGas : Rat := avogadro * boltzmann

/-- Standard acceleration due to gravity, `g_n = 9.806 65 m/s²` (3rd CGPM, 1901). A convention,
not the gravity at a site. -/
@[macro_inline] def standardGravity : Rat := 980665 / 100000

/-- A fraction below `σ`, from a lower bound of `π`. -/
@[macro_inline] def stefanLo : Rat :=
  2 * TrigBounds.piLo ^ 5 * boltzmann ^ 4 / (15 * planck ^ 3 * speedOfLight ^ 2)

/-- A fraction above `σ`, from an upper bound of `π`. -/
@[macro_inline] def stefanHi : Rat :=
  2 * TrigBounds.piHi ^ 5 * boltzmann ^ 4 / (15 * planck ^ 3 * speedOfLight ^ 2)

end Constants

end Englib

