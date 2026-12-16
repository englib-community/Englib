/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.EnvironmentalBiotech.Langmuir.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Langmuir biosorption

A biosorbent in a solution of concentration `C` holds `q = qₘ K C / (1 + K C)` per unit mass
(Langmuir): never more than the capacity `qₘ`, and more at a higher concentration.

## Main definitions

* `Langmuir.uptake`.

## Main statements

* `Langmuir.uptake_le`: **never more than the capacity**.
* `Langmuir.uptake_mono`: **a higher concentration, more uptake**.

## Implementation notes

Equilibrium on one kind of site; the constants are fitted to tests on this sorbent and this
solution.

## Tags

biosorption, Langmuir isotherm, adsorption, heavy metals

## Summary

- Contents: uptake of a biosorbent
- Results: **never more than the capacity; more at a higher concentration**

## Field

ANZSRC 2020 `410303`
-/

@[expose] public section

namespace Englib

namespace Langmuir

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Uptake per mass: capacity `qm`, affinity `b`, concentration `C`. -/
def uptake (qm b C : K) : K := qm * b * C / (1 + b * C)

/-- The checker's `uptakeQ` (over `ℚ`, in `Defs`) is `uptake`. -/
theorem uptakeQ_eq (qm b C : ℚ) :
    uptakeQ qm b C = uptake qm b C := rfl

/-- **Never more than the capacity.** -/
theorem uptake_le {qm b C : K} (hq : 0 ≤ qm) (hbC : 0 ≤ b * C) : uptake qm b C ≤ qm := by
  unfold uptake
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **A higher concentration, more uptake.** -/
theorem uptake_mono {qm b C C' : K} (hq : 0 ≤ qm) (hb : 0 ≤ b) (hC : 0 ≤ C) (h : C ≤ C') :
    uptake qm b C ≤ uptake qm b C' := by
  unfold uptake
  have h1 : 0 < 1 + b * C := by nlinarith
  have h2 : 0 < 1 + b * C' := by nlinarith
  rw [div_le_div_iff₀ h1 h2]
  have : 0 ≤ qm * b * (C' - C) := mul_nonneg (mul_nonneg hq hb) (by linarith)
  nlinarith

end Langmuir

end Englib
