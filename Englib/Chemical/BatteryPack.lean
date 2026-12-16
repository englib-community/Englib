/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Chemical.BatteryPack.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Battery packs

`s` cells in series make a string; `p` strings in parallel make the pack.

## Main definitions

* `BatteryPack.voltage`, `BatteryPack.capacity`, `BatteryPack.energy`.
* `BatteryPack.runtime`: hours at a constant current.

## Main statements

* `BatteryPack.energy_eq`: **the energy depends only on the number of cells**, not on how they are
  wired.
* `BatteryPack.runtime_mul`: the runtime times the current gives back the capacity.

## Implementation notes

Identical cells; the voltage is taken constant during the discharge (nominal voltage).

## Tags

battery, series, parallel, capacity, energy

## Summary

- Contents: cells in series and in parallel
- Results: **the energy depends only on the number of cells**

## Field

ANZSRC 2020 `400404`
-/

@[expose] public section

namespace Englib

namespace BatteryPack

variable {K : Type} [Field K]

/-- Pack voltage (V): `s` cells of voltage `v` in series. -/
def voltage (s : ℕ) (v : K) : K := s * v

/-- The checker's `voltageQ` (over `ℚ`, in `Defs`) is `voltage`. -/
theorem voltageQ_eq (s : ℕ) (v : ℚ) :
    voltageQ s v = voltage s v := rfl

/-- Pack capacity (Ah): `p` strings of cells of capacity `c` in parallel. -/
def capacity (p : ℕ) (c : K) : K := p * c

/-- The checker's `capacityQ` (over `ℚ`, in `Defs`) is `capacity`. -/
theorem capacityQ_eq (p : ℕ) (c : ℚ) :
    capacityQ p c = capacity p c := rfl

/-- Pack energy (Wh). -/
def energy (s p : ℕ) (v c : K) : K := voltage s v * capacity p c

/-- The checker's `energyQ` (over `ℚ`, in `Defs`) is `energy`. -/
theorem energyQ_eq (s p : ℕ) (v c : ℚ) :
    energyQ s p v c = energy s p v c := by simp only [energyQ, energy, voltageQ_eq, capacityQ_eq]

/-- Hours of use at a current `I` (A). -/
def runtime (p : ℕ) (c I : K) : K := capacity p c / I

/-- The checker's `runtimeQ` (over `ℚ`, in `Defs`) is `runtime`. -/
theorem runtimeQ_eq (p : ℕ) (c I : ℚ) :
    runtimeQ p c I = runtime p c I := by simp only [runtimeQ, runtime, capacityQ_eq]

/-- **The energy depends only on the number of cells.** -/
theorem energy_eq (s p : ℕ) (v c : K) : energy s p v c = ((s * p : ℕ) : K) * (v * c) := by
  unfold energy voltage capacity
  push_cast
  ring

/-- The runtime times the current gives back the capacity. -/
theorem runtime_mul (p : ℕ) (c : K) {I : K} (hI : I ≠ 0) : runtime p c I * I = capacity p c := by
  unfold runtime
  field_simp

end BatteryPack

end Englib
