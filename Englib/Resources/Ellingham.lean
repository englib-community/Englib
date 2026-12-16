/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Resources.Ellingham.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# When a metal oxide can be reduced (Ellingham)

A reaction runs when `ΔG = ΔH - T ΔS ≤ 0`. For reductions with carbon, `ΔS > 0`: hot enough, they
run.

## Main definitions

* `Ellingham.gibbs`: `ΔH - T ΔS`.
* `Ellingham.minTemp`: `ΔH / ΔS`.

## Main statements

* `Ellingham.runs_iff`: **with `ΔS > 0`, the reaction runs exactly above `ΔH / ΔS`**.
* `Ellingham.lower`: a coupling with `ΔG` more negative runs at any temperature where the first one
  runs.

## Implementation notes

`ΔH` and `ΔS` taken constant with temperature (the straight lines of the Ellingham diagram);
kinetics are not included.

## Tags

Ellingham diagram, Gibbs energy, reduction, pyrometallurgy

## Summary

- Contents: when a metal oxide can be reduced
- Results: **the reaction runs exactly above `ΔH / ΔS`** when the entropy grows

## Field

ANZSRC 2020 `401908`
-/

@[expose] public section

namespace Englib

namespace Ellingham

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Gibbs energy change (J/mol) at the temperature `T` (K). -/
def gibbs (ΔH ΔS T : K) : K := ΔH - T * ΔS

/-- The checker's `gibbsQ` (over `ℚ`, in `Defs`) is `gibbs`. -/
theorem gibbsQ_eq (ΔH ΔS T : ℚ) :
    gibbsQ ΔH ΔS T = gibbs ΔH ΔS T := rfl

/-- Lowest temperature at which the reaction runs. -/
def minTemp (ΔH ΔS : K) : K := ΔH / ΔS

/-- The checker's `minTempQ` (over `ℚ`, in `Defs`) is `minTemp`. -/
theorem minTempQ_eq (ΔH ΔS : ℚ) :
    minTempQ ΔH ΔS = minTemp ΔH ΔS := rfl

/-- **With `ΔS > 0`, the reaction runs exactly above `ΔH / ΔS`.** -/
theorem runs_iff {ΔH ΔS T : K} (hS : 0 < ΔS) : gibbs ΔH ΔS T ≤ 0 ↔ minTemp ΔH ΔS ≤ T := by
  unfold gibbs minTemp
  rw [div_le_iff₀ hS, sub_nonpos]

omit [IsStrictOrderedRing K] in
/-- A reaction with a lower `ΔG` runs wherever the first one runs. -/
theorem lower {ΔH ΔS ΔH' ΔS' T : K} (h : gibbs ΔH' ΔS' T ≤ gibbs ΔH ΔS T)
    (hr : gibbs ΔH ΔS T ≤ 0) : gibbs ΔH' ΔS' T ≤ 0 :=
  h.trans hr

end Ellingham

end Englib
