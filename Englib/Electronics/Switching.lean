/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Electronics.Switching.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Power of digital chips

A logic gate charges and empties its load capacitance each time it switches.

## Main definitions

* `Switching.power`: dynamic power `a C V² f`.
* `Switching.energyPerCycle`: `a C V²`.

## Main statements

* `Switching.power_eq`: power is energy per cycle times frequency.
* `Switching.half_voltage`: **half the voltage, a quarter of the power**.
* `Switching.scale`: lowering voltage and frequency together by `s` divides the power by `s³`.

## Implementation notes

Leakage and short-circuit currents are not included. `a` is the share of gates that switch in a
cycle.

## Tags

CMOS, dynamic power, voltage scaling

## Summary

- Contents: power of digital chips
- Results: half the voltage, a quarter of the power

## Field

ANZSRC 2020 `400908`
-/

@[expose] public section

namespace Englib

namespace Switching

variable {K : Type} [Field K] [CharZero K]

/-- Dynamic power (W): activity `a`, capacitance `C` (F), supply `V` (V), clock `f` (Hz). -/
def power (a C V f : K) : K := a * C * V ^ 2 * f

/-- The checker's `powerQ` (over `ℚ`, in `Defs`) is `power`. -/
theorem powerQ_eq (a C V f : ℚ) :
    powerQ a C V f = power a C V f := rfl

/-- Energy per clock cycle (J). -/
def energyPerCycle (a C V : K) : K := a * C * V ^ 2

/-- The checker's `energyPerCycleQ` (over `ℚ`, in `Defs`) is `energyPerCycle`. -/
theorem energyPerCycleQ_eq (a C V : ℚ) :
    energyPerCycleQ a C V = energyPerCycle a C V := rfl

omit [CharZero K] in
/-- Power is energy per cycle times frequency. -/
theorem power_eq (a C V f : K) : power a C V f = energyPerCycle a C V * f := by
  unfold power energyPerCycle
  ring

/-- **Half the voltage, a quarter of the power.** -/
theorem half_voltage (a C V f : K) : power a C (V / 2) f = power a C V f / 4 := by
  unfold power
  ring

omit [CharZero K] in
/-- Lowering voltage and frequency by `s` divides the power by `s³`. -/
theorem scale (a C V f s : K) : power a C (V / s) (f / s) = power a C V f / s ^ 3 := by
  unfold power
  ring

end Switching

end Englib
