/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.IndustrialBiotech.Aeration.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Oxygen for cells in a fermenter

Air bubbles transfer oxygen at `kLa (C* - C)`; the cells use it at a rate `OUR`. In steady state
both are equal.

## Main definitions

* `Aeration.transfer`: `kLa (C* - C)`.
* `Aeration.steady`: steady oxygen level `C* - OUR / kLa`.

## Main statements

* `Aeration.transfer_steady`: in steady state, supply equals demand.
* `Aeration.steady_nonneg_iff`: **oxygen remains exactly when the demand is at most `kLa C*`**.

## Tags

oxygen transfer, kLa, bioreactor, bioprocessing

## Summary

- Contents: oxygen for cells in a fermenter
- Results: **the cells get enough oxygen exactly when their demand is below `kLa C*`**

## Field

ANZSRC 2020 `310602`
-/

@[expose] public section

namespace Englib

namespace Aeration

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Oxygen transfer rate (mg/(L h)): `kLa` (1/h), saturation `Cs` and level `C` (mg/L). -/
def transfer (kLa Cs C : K) : K := kLa * (Cs - C)

/-- The checker's `transferQ` (over `ℚ`, in `Defs`) is `transfer`. -/
theorem transferQ_eq (kLa Cs C : ℚ) :
    transferQ kLa Cs C = transfer kLa Cs C := rfl

/-- Steady oxygen level for an uptake rate `our`. -/
def steady (kLa Cs our : K) : K := Cs - our / kLa

/-- The checker's `steadyQ` (over `ℚ`, in `Defs`) is `steady`. -/
theorem steadyQ_eq (kLa Cs our : ℚ) :
    steadyQ kLa Cs our = steady kLa Cs our := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- In steady state, supply equals demand. -/
theorem transfer_steady {kLa Cs our : K} (h : kLa ≠ 0) : transfer kLa Cs
    (steady kLa Cs our) = our := by
  unfold transfer steady
  field_simp
  ring

/-- **Oxygen remains exactly when the demand is at most `kLa Cs`.** -/
theorem steady_nonneg_iff {kLa Cs our : K} (h : 0 < kLa) :
    0 ≤ steady kLa Cs our ↔ our ≤ kLa * Cs := by
  unfold steady
  rw [sub_nonneg, div_le_iff₀ h, mul_comm]

end Aeration

end Englib
