/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Nanotechnology.CoulombBlockade.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Coulomb blockade

Adding one electron of charge `e` to an island of capacitance `C` costs `e² / (2 C)`. A smaller
island costs more, which is why single-electron devices need small islands or low temperatures.

## Main definitions

* `CoulombBlockade.charging`.

## Main statements

* `CoulombBlockade.charging_anti`: **a smaller island, a higher cost**.

## Implementation notes

The classical charging energy; tunnel resistances well above the resistance quantum are
assumed, and how many times the thermal energy is enough is the designer's choice.

## Tags

Coulomb blockade, single-electron transistor, charging energy

## Summary

- Contents: charging energy of an island
- Results: **a smaller island, a higher cost**

## Field

ANZSRC 2020 `401804`
-/

@[expose] public section

namespace Englib

namespace CoulombBlockade

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Charging energy (J): charge `e` (C), capacitance `C` (F). -/
def charging (e C : K) : K := e ^ 2 / (2 * C)

/-- The checker's `chargingQ` (over `ℚ`, in `Defs`) is `charging`. -/
theorem chargingQ_eq (e C : ℚ) :
    chargingQ e C = charging e C := rfl

/-- **A smaller island, a higher cost.** -/
theorem charging_anti {e C C' : K} (hC : 0 < C) (h : C ≤ C') : charging e C' ≤ charging e C :=
  div_le_div_of_nonneg_left (sq_nonneg e) (by linarith) (by linarith)

end CoulombBlockade

end Englib
