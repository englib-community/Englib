/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Mechanical.Thermal.Rankine.Defs
public import Englib.Core.Water.Entropy

/-!
# The steam (Rankine) cycle: net power, efficiency and the second law

A steam power plant runs water around a loop of four steps, in steady state:

1. the **pump** raises boiling water from the condenser (temperature `T_c`, dryness 0) to the
   boiler pressure `p`, as liquid at `T_f`;
2. the **boiler** heats it into steam at `p` and `T_s`;
3. the **turbine** expands it down to wet steam at `T_c` with dryness `x`;
4. the **condenser** turns it back into boiling water at `T_c`.

With the enthalpies of IAPWS-IF97 (`Englib.Core.Water`), the powers per unit of flow are
differences of enthalpies; they close exactly (`Rankine.Cycle.energy`). The test
`Rankine.Cycle.Check` uses the exact bounds of the wet steam enthalpies and entropies, and
proves: **the net power is at least the power asked, the efficiency at least the one asked**,
and the second law holds in the turbine and in the pump (the entropy does not fall), so the
states given can be reached by real machines without exchanging heat.

## Main definitions

* `Rankine.Cycle`: pressures, temperatures, dryness and flow.
* `Rankine.Cycle.netPower`, `heatIn`, `heatOut`, `turbinePower`, `pumpPower` (kW).
* `Rankine.Cycle.Check`: the exact test, with the hints of `Core.Water`.

## Main statements

* `Rankine.Cycle.energy`: net power = heat in − heat out.
* `Rankine.Cycle.Check.power_le`: **net power at least `minPower`**.
* `Rankine.Cycle.Check.efficiency_le`: **efficiency at least `minEfficiency`**.
* `Rankine.Cycle.Check.turbine_entropy`, `Rankine.Cycle.Check.pump_entropy`: **the second law**.

## Implementation notes

Units: MPa, K, kg/s, kJ/kg, kW. Pressure drops in pipes and the boiler, heat losses, and the
work of auxiliaries are not modelled; the condenser outlet is boiling water (no subcooling). The
boiler pressure must be above the condenser's saturation pressure. The efficiency is the net
power over the heat given to the water, not over the fuel burnt.

## Tags

Rankine cycle, steam power plant, efficiency, IAPWS-IF97, second law

## Summary

- Contents: the steam (Rankine) cycle: pump, boiler, turbine with wet outlet, condenser
- Results: **net power and efficiency at least those asked**, with IAPWS-IF97 enthalpies;
  the second law in the turbine and the pump; the energy balance closes

## Field

ANZSRC 2020 `401703`
-/

@[expose] public section

namespace Englib

namespace Rankine

open IF97 SteamBalance

namespace Cycle

variable (C : Cycle)

/-- Enthalpy of the boiling water leaving the condenser, kJ/kg. -/
noncomputable def hCond : ℝ := wetEnthalpy C.condenserTemperature 0

/-- Enthalpy of the wet steam at the turbine outlet, kJ/kg. -/
noncomputable def hOut : ℝ := wetEnthalpy C.condenserTemperature C.dryness

/-- Power taken by the pump, kW. -/
noncomputable def pumpPower : ℝ := C.flow * (C.hFeed - C.hCond)

/-- Power given by the turbine, kW. -/
noncomputable def turbinePower : ℝ := C.flow * (C.hSteam - C.hOut)

/-- Heat power taken by the condenser, kW. -/
noncomputable def heatOut : ℝ := C.flow * (C.hOut - C.hCond)

/-- Net power: turbine power minus pump power, kW. -/
noncomputable def netPower : ℝ := C.turbinePower - C.pumpPower

/-- **The energy balance closes**: net power = heat in − heat out. -/
theorem energy : C.netPower = C.heatIn - C.heatOut := by
  simp only [netPower, turbinePower, pumpPower, heatIn, heatOut]
  push_cast
  ring

/-- A lower bound of the net power per unit of flow, from the bounds of the wet enthalpies
(hints `pc`, `w` of `Wet.Box`). -/
def netLo (pc w : ℚ) : ℚ :=
  C.hSteam - C.hFeed -
    (Wet.center C.condenserTemperature C.dryness pc + Wet.err C.condenserTemperature C.dryness pc w)
    + (Wet.center C.condenserTemperature 0 pc - Wet.err C.condenserTemperature 0 pc w)

/-- The checker's `netLoQ` (over `ℚ`, in `Defs`) is `netLo`. -/
theorem netLoQ_eq (pc w : ℚ) :
    netLoQ C pc w = netLo C pc w := by simp only [netLoQ, netLo, Englib.IF97.Wet.errQ_eq]

/-- **Exact test.** The hints: `bs` and `bf` for the steam and feed water (`Core.Water`), `lo`,
`hi`, `pc`, `w` for the wet steam (`Wet.Box`), `ki`, `k1`, `k2` for the logarithms, `n` terms of
the series. It asks: steam of region 2 at the turbine inlet, liquid of region 1 after the pump,
wet steam bounded at the condenser for the dryness `x` and for `0`, the boiler pressure above
the condenser's, a positive flow and heat; the second law in the turbine and in the pump; and
`minPower`, `minEfficiency` below what the bounds give. -/
def Check (bs bf lo hi pc w : ℚ) (ki k1 k2 : ℤ) (n : ℕ) (minPower minEfficiency : ℚ) : Prop :=
  Steam.Check C.pressure C.steamTemperature bs ∧ Liquid.Check C.pressure C.feedTemperature bf ∧
    Wet.Box C.condenserTemperature 0 lo hi pc w ∧ pc + w < C.pressure ∧ 0 < C.flow ∧
    0 < C.hSteam - C.hFeed ∧ C.turbine.SecondLaw lo hi pc w ki k1 k2 n ∧
    Wet.entropyHi C.condenserTemperature 0 pc w k1 n ≤ rawEntropy1 C.pressure C.feedTemperature ∧
    minPower ≤ C.flow * C.netLo pc w ∧ minEfficiency * (C.hSteam - C.hFeed) ≤ C.netLo pc w

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- The checker's `CheckQ` (over `ℚ`, in `Defs`) is `Check`. -/
theorem CheckQ_eq (bs bf lo hi pc w : ℚ) (ki k1 k2 : ℤ) (n : ℕ) (minPower minEfficiency : ℚ) :
    CheckQ C bs bf lo hi pc w ki k1 k2 n minPower minEfficiency =
      Check C bs bf lo hi pc w ki k1 k2 n minPower minEfficiency := by
  simp only [CheckQ, Check,
      (by ext; simp only [Englib.Rankine.Cycle.netLoQ_eq] : @Englib.Rankine.Cycle.netLoQ =
        @Englib.Rankine.Cycle.netLo), (by ext; simp only [Englib.IF97.Wet.entropyHiQ_eq] :
        @Englib.IF97.Wet.entropyHiQ = @Englib.IF97.Wet.entropyHi), (by ext; simp only
        [Englib.SteamBalance.Turbine.SecondLawQ_eq] : @Englib.SteamBalance.Turbine.SecondLawQ =
        @Englib.SteamBalance.Turbine.SecondLaw), (by ext; simp only
        [Englib.SteamBalance.WetTurbine.SecondLawQ_eq] : @Englib.SteamBalance.WetTurbine.SecondLawQ
        = @Englib.SteamBalance.WetTurbine.SecondLaw)]

instance (bs bf lo hi pc w : ℚ) (ki k1 k2 : ℤ) (n : ℕ) (minPower minEfficiency : ℚ) :
    Decidable (C.Check bs bf lo hi pc w ki k1 k2 n minPower minEfficiency) := by
  unfold Check; infer_instance

variable {C} {bs bf lo hi pc w : ℚ} {ki k1 k2 : ℤ} {n : ℕ} {minPower minEfficiency : ℚ}

/-- The steam at the turbine inlet is in region 2. -/
theorem Check.steam (h : C.Check bs bf lo hi pc w ki k1 k2 n minPower minEfficiency) :
    Steam C.pressure C.steamTemperature := h.1.valid

/-- The feed water after the pump is liquid (region 1). -/
theorem Check.feed (h : C.Check bs bf lo hi pc w ki k1 k2 n minPower minEfficiency) :
    Liquid C.pressure C.feedTemperature := h.2.1.valid

/-- The heat given in the boiler is positive. -/
theorem Check.heatIn_pos (h : C.Check bs bf lo hi pc w ki k1 k2 n minPower minEfficiency) :
    0 < C.heatIn := mul_pos h.2.2.2.2.1 h.2.2.2.2.2.1

/-- The net power per unit of flow is at least `netLo`. -/
theorem Check.netLo_le (h : C.Check bs bf lo hi pc w ki k1 k2 n minPower minEfficiency) :
    (C.netLo pc w : ℝ) ≤ C.hSteam - C.hOut - (C.hFeed - C.hCond) := by
  obtain ⟨-, -, h0, -, -, -, ⟨hx, -⟩, -⟩ := h
  have a := abs_le.mp hx.abs_sub_le
  have b := abs_le.mp h0.abs_sub_le
  simp only [netLo, hOut, hCond, turbine] at *
  push_cast
  linarith [a.1, a.2, b.1, b.2]

/-- **The net power is at least `minPower`.** -/
theorem Check.power_le (h : C.Check bs bf lo hi pc w ki k1 k2 n minPower minEfficiency) :
    (minPower : ℝ) ≤ C.netPower := by
  have hf : (0 : ℝ) ≤ C.flow := by exact_mod_cast h.2.2.2.2.1.le
  have hm : (minPower : ℝ) ≤ C.flow * C.netLo pc w := by exact_mod_cast h.2.2.2.2.2.2.2.2.1
  have := mul_le_mul_of_nonneg_left h.netLo_le hf
  simp only [netPower, turbinePower, pumpPower]
  nlinarith [this, hm]

/-- **The efficiency, net power over heat in, is at least `minEfficiency`.** -/
theorem Check.efficiency_le (h : C.Check bs bf lo hi pc w ki k1 k2 n minPower minEfficiency) :
    (minEfficiency : ℝ) ≤ C.netPower / C.heatIn := by
  have hq : (0 : ℝ) < C.heatIn := by exact_mod_cast h.heatIn_pos
  have hf : (0 : ℝ) < C.flow := by exact_mod_cast h.2.2.2.2.1
  have he : (minEfficiency : ℝ) * (C.hSteam - C.hFeed) ≤ C.netLo pc w := by
    exact_mod_cast h.2.2.2.2.2.2.2.2.2
  rw [le_div_iff₀ hq]
  have := h.netLo_le
  simp only [netPower, turbinePower, pumpPower, heatIn]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left (he.trans this) hf.le]

/-- **Second law in the turbine**: the entropy of the steam does not fall. -/
theorem Check.turbine_entropy (h : C.Check bs bf lo hi pc w ki k1 k2 n minPower minEfficiency) :
    entropy2 C.pressure C.steamTemperature ≤ wetEntropy C.condenserTemperature C.dryness :=
  h.2.2.2.2.2.2.1.le

/-- **Second law in the pump**: the entropy of the water does not fall. -/
theorem Check.pump_entropy (h : C.Check bs bf lo hi pc w ki k1 k2 n minPower minEfficiency) :
    wetEntropy C.condenserTemperature 0 ≤ entropy1 C.pressure C.feedTemperature := by
  obtain ⟨-, -, h0, -, -, -, hl, hp, -⟩ := h
  have a := (Wet.wetEntropy_mem h0 hl.2.2.1 hl.2.2.2.1 n).2
  have b : ((Wet.entropyHi C.condenserTemperature 0 pc w k1 n : ℚ) : ℝ) ≤
      rawEntropy1 C.pressure C.feedTemperature := by exact_mod_cast hp
  rw [entropy1_eq]
  linarith

end Cycle

end Rankine

end Englib
