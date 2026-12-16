/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Materials.Piezo.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Piezoelectric sensors and actuators

A piezoelectric crystal gives a charge `d F` for a force `F` (coefficient `d`, C/N). Used the other
way, a voltage `V` stretches each layer by `d V`.

## Main definitions

* `Piezo.charge`, `Piezo.voltage`, `Piezo.stroke`.

## Main statements

* `Piezo.voltage_double`: twice the force, twice the voltage.
* `Piezo.stroke_layers`: **a stack of `n` layers moves `n` times further** for the same voltage.

## Implementation notes

Linear, quasi-static; charge leakage (sensors drift under a constant force) is not included.

## Tags

piezoelectric, sensor, actuator, functional materials

## Summary

- Contents: piezoelectric sensors
- Results: charge proportional to force; **a stack of `n` layers moves `n` times further**

## Field

ANZSRC 2020 `401605`
-/

@[expose] public section

namespace Englib

namespace Piezo

variable {K : Type} [Field K]

/-- Charge (C): coefficient `d` (C/N), force `F` (N). -/
def charge (d F : K) : K := d * F

/-- The checker's `chargeQ` (over `ℚ`, in `Defs`) is `charge`. -/
theorem chargeQ_eq (d F : ℚ) :
    chargeQ d F = charge d F := rfl

/-- Open-circuit voltage (V) on a capacitance `C` (F). -/
def voltage (d F C : K) : K := charge d F / C

/-- The checker's `voltageQ` (over `ℚ`, in `Defs`) is `voltage`. -/
theorem voltageQ_eq (d F C : ℚ) :
    voltageQ d F C = voltage d F C := by simp only [voltageQ, voltage, chargeQ_eq]

/-- Stroke (m) of a stack of `n` layers at a voltage `V`. -/
def stroke (n : ℕ) (d V : K) : K := n * (d * V)

/-- The checker's `strokeQ` (over `ℚ`, in `Defs`) is `stroke`. -/
theorem strokeQ_eq (n : ℕ) (d V : ℚ) :
    strokeQ n d V = stroke n d V := rfl

/-- Twice the force, twice the voltage. -/
theorem voltage_double (d F C : K) : voltage d (2 * F) C = 2 * voltage d F C := by
  unfold voltage charge
  ring

/-- **`n` layers move `n` times further.** -/
theorem stroke_layers (n : ℕ) (d V : K) : stroke n d V = n * stroke 1 d V := by
  simp [stroke]

end Piezo

end Englib
