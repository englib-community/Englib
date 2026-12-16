/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.EnvironmentalBiotech.Biogas.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Biogas

A digester fed with volatile solids `VS` (kg) gives `VS × B` of methane (m³), where `B` is the
methane yield of the feed (m³/kg). Burnt, it gives `H` (MJ/m³).

## Main definitions

* `Biogas.methane`: `VS B` (m³).
* `Biogas.energy`: `VS B H` (MJ).

## Main statements

* `Biogas.enough_iff`: **at least `E` exactly when `E / (B H) ≤ VS`**.
* `Biogas.energy_add`: two feeds of the same kind add up.

## Implementation notes

The yield `B` is measured on the feed (it is lower in practice than the theoretical yield). Steady
operation.

## Tags

anaerobic digestion, biogas, methane

## Summary

- Contents: biogas from a digester
- Results: **a digester gives the energy `E` exactly when the volatile solids fed are at least `E /
  (B H)`**

## Field

ANZSRC 2020 `410303`
-/

@[expose] public section

namespace Englib

namespace Biogas

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Methane `VS B` (m³). -/
def methane (VS B : K) : K := VS * B

/-- The checker's `methaneQ` (over `ℚ`, in `Defs`) is `methane`. -/
theorem methaneQ_eq (VS B : ℚ) :
    methaneQ VS B = methane VS B := rfl

/-- Energy `VS B H` (MJ). -/
def energy (VS B H : K) : K := methane VS B * H

/-- The checker's `energyQ` (over `ℚ`, in `Defs`) is `energy`. -/
theorem energyQ_eq (VS B H : ℚ) :
    energyQ VS B H = energy VS B H := by simp only [energyQ, energy, methaneQ_eq]

/-- **At least `E` exactly when `E / (B H) ≤ VS`.** -/
theorem enough_iff {VS B H E : K} (hBH : 0 < B * H) : E ≤ energy VS B H ↔ E / (B * H) ≤ VS := by
  unfold energy methane
  rw [div_le_iff₀ hBH, mul_assoc]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Two feeds of the same kind add up. -/
theorem energy_add (VS VS' B H : K) : energy (VS + VS') B H = energy VS B H + energy VS' B H := by
  unfold energy methane
  ring

end Biogas

end Englib
