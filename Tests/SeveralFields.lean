/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests: One model for several engineering fields

Checked when `Tests` is built (`lake build Tests` or `lake test`): `decide +kernel` goals
are checked by the kernel, and `#guard` fails the build if its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-! ## One model for several engineering fields -/

/-- 2.4: methane combustion `CH₄ + 2 O₂ → CO₂ + 2 H₂O` (elements C, H, O;
species CH₄, O₂, CO₂, H₂O). -/
def methane : Reaction (Fin 3) (Fin 4) :=
  ⟨!![1, 0, 1, 0; 4, 0, 0, 2; 0, 2, 2, 1], ![-1, -2, 1, 2]⟩

example : methane.Balanced := by decide

/-- With one `O₂` instead of two the oxygen does not balance. -/
example : ¬ (⟨methane.composition, ![-1, -1, 1, 2]⟩ : Reaction (Fin 3) (Fin 4)).Balanced := by
  decide

/-- Hence the masses balance for any atomic masses (here C = 12, H = 1, O = 16). -/
example : ∑ s, (methane.nu s : ℚ) * methane.molarMass ![12, 1, 16] s = 0 :=
  (by decide : methane.Balanced).mass_conserved _

-- 2.5: glass fibres (72 GPa, 60 %) in epoxy (3.5 GPa): Reuss ≈ 8.3 ≤ Voigt = 44.6.
#guard Composite.voigt ![(3 : ℚ) / 5, 2 / 5] ![72, 7 / 2] == 223 / 5
#guard decide (Composite.reuss ![(3 : ℚ) / 5, 2 / 5] ![72, 7 / 2] ≤
  Composite.voigt ![(3 : ℚ) / 5, 2 / 5] ![72, 7 / 2])

-- 2.6: half of the drug retained between doses: peaks 1, 3/2, 7/4, …, below 2.
#guard Dosing.peak (1 : ℚ) (1 / 2) 2 == 7 / 4

-- 2.7: 90 % then 50 % removal gives 95 % overall (between 90 % and 140 %).
#guard Treatment.removal ![(9 : ℚ) / 10, 1 / 2] == 19 / 20

-- 2.8: μ_max = 1/h, K_s = 2, Y = 1/2, D = 1/2 /h, S_in = 10: S* = 2, X* = 4.
#guard (⟨1, 2, 1 / 2, 1 / 2, 10⟩ : Chemostat ℚ).sStar == 2
#guard (⟨1, 2, 1 / 2, 1 / 2, 10⟩ : Chemostat ℚ).xStar == 4

-- 2.9: 90 % of V_max needs S = 9 K_m.
#guard (⟨10, 2⟩ : Enzyme ℚ).rate 18 == 9

/-- 2.10: halving a quantum dot quadruples its levels. -/
example (h m L : ℝ) (hm : m ≠ 0) (hL : L ≠ 0) :
    Nano.boxEnergy h m ((1 / 2) * L) 1 = 4 * Nano.boxEnergy h m L 1 := by
  rw [Nano.boxEnergy_scale h m L _ 1 hm hL (by norm_num)]
  ring

/-- 2.11: a 12-D process leaves at most `N₀ · 10⁻¹²` survivors. -/
example {ι : Type} [Fintype ι] (Dref Tref z N₀ : ℝ) (hD : 0 < Dref) (hN : 0 ≤ N₀) (t T : ι → ℝ)
    (hF : 12 * Dref ≤ Thermal.lethality 10 Tref z t T) :
    N₀ * ∏ i, (10 : ℝ) ^ (-(t i / Thermal.dValue 10 Dref Tref z (T i))) ≤
      N₀ * (10 : ℝ) ^ (-12 : ℝ) :=
  Thermal.survivors_le (by norm_num) hD Tref z N₀ 12 hN t T hF

end Englib.Tests
