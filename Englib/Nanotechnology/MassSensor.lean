/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Nanotechnology.MassSensor.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Resonant mass sensors

A micro-cantilever of stiffness `k` and mass `m` vibrates at `ω² = k / m`. A particle of mass `Δm`
that lands on it lowers the frequency; the shift gives the mass.

## Main definitions

* `MassSensor.omegaSq`: `k / m`.
* `MassSensor.added`: `k / ω² - k / ω₀²`.

## Main statements

* `MassSensor.added_eq`: **the added mass is read exactly from the two frequencies**.
* `MassSensor.omegaSq_anti`: more mass, lower frequency.

## Implementation notes

Point mass at the tip, lumped into `m`; the stiffness does not change.

## Tags

micro- and nanosystems, cantilever, mass sensing, resonance

## Summary

- Contents: resonant mass sensors
- Results: **the added mass is read exactly from the two frequencies**

## Field

ANZSRC 2020 `401801`
-/

@[expose] public section

namespace Englib

namespace MassSensor

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Square of the angular frequency. -/
def omegaSq (k m : K) : K := k / m

/-- The checker's `omegaSqQ` (over `ℚ`, in `Defs`) is `omegaSq`. -/
theorem omegaSqQ_eq (k m : ℚ) :
    omegaSqQ k m = omegaSq k m := rfl

/-- Added mass from the squared frequencies after (`ω²`) and before (`ω₀²`). -/
def added (k w w₀ : K) : K := k / w - k / w₀

/-- The checker's `addedQ` (over `ℚ`, in `Defs`) is `added`. -/
theorem addedQ_eq (k w w₀ : ℚ) :
    addedQ k w w₀ = added k w w₀ := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **The added mass is read exactly from the two frequencies.** -/
theorem added_eq {k : K} (hk : k ≠ 0) (m Δm : K) :
    added k (omegaSq k (m + Δm)) (omegaSq k m) = Δm := by
  unfold added omegaSq
  field_simp
  ring

/-- More mass, lower frequency. -/
theorem omegaSq_anti {k m m' : K} (hk : 0 ≤ k) (hm : 0 < m) (h : m ≤ m') :
    omegaSq k m' ≤ omegaSq k m :=
  div_le_div_of_nonneg_left hk hm h

end MassSensor

end Englib
