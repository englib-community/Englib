/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Biomedical.Infusion.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Setting an infusion pump

A drug is prescribed as a dose rate `D` (mg per kg of body weight per hour). The bag holds `C`
mg/mL.

## Main definitions

* `Infusion.rate`: pump rate (mL/h).
* `Infusion.dose`: dose received (mg/kg) after `t` hours at a rate `r`.
* `Infusion.drops`: drops per minute for a giving set of `n` drops per mL.

## Main statements

* `Infusion.dose_rate`: **the rate found gives exactly the prescribed dose**.
* `Infusion.empty`: when a bag of volume `V` is empty.

## Implementation notes

Arithmetic only. Prescribing is not engineering: the numbers come from the prescriber.

## Tags

infusion pump, dose rate, medical devices

## Summary

- Contents: setting an infusion pump
- Results: **the pump rate found gives exactly the prescribed dose**

## Field

ANZSRC 2020 `400308`
-/

@[expose] public section

namespace Englib

namespace Infusion

variable {K : Type} [Field K]

/-- Pump rate (mL/h): dose rate `D` (mg/kg/h), weight `W` (kg), concentration `C` (mg/mL). -/
def rate (D W C : K) : K := D * W / C

/-- The checker's `rateQ` (over `ℚ`, in `Defs`) is `rate`. -/
theorem rateQ_eq (D W C : ℚ) :
    rateQ D W C = rate D W C := rfl

/-- Dose (mg/kg) after `t` hours at a rate `r`. -/
def dose (r C W t : K) : K := r * C * t / W

/-- The checker's `doseQ` (over `ℚ`, in `Defs`) is `dose`. -/
theorem doseQ_eq (r C W t : ℚ) :
    doseQ r C W t = dose r C W t := rfl

/-- Drops per minute for `n` drops per mL. -/
def drops (r n : K) : K := r * n / 60

/-- The checker's `dropsQ` (over `ℚ`, in `Defs`) is `drops`. -/
theorem dropsQ_eq (r n : ℚ) :
    dropsQ r n = drops r n := rfl

/-- **The rate found gives exactly the prescribed dose.** -/
theorem dose_rate {D W C : K} (hW : W ≠ 0) (hC : C ≠ 0) (t : K) :
    dose (rate D W C) C W t = D * t := by
  unfold dose rate
  field_simp

/-- A bag of volume `V` is empty after `V / r` hours. -/
theorem empty {r V : K} (hr : r ≠ 0) : r * (V / r) = V := by
  field_simp

end Infusion

end Englib
