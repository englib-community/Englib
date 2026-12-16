/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.OtherEngineering.StrainGauge.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Strain gauges

A strain gauge of gauge factor `F` and resistance `R` changes by `ΔR = F ε R` under the strain `ε`;
read back, the strain is `ΔR / (F R)`. The two are inverse.

## Main definitions

* `StrainGauge.change`.
* `StrainGauge.strain`.

## Main statements

* `StrainGauge.strain_change`: **reading back the change gives the strain**.

## Implementation notes

Small strains and a linear gauge; temperature and transverse sensitivity are corrected
separately.

## Tags

strain gauge, gauge factor, instrumentation

## Summary

- Contents: resistance change and strain of a gauge
- Results: **reading back the change gives the strain**

## Field

ANZSRC 2020 `409902`
-/

@[expose] public section

namespace Englib

namespace StrainGauge

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Resistance change (Ω): gauge factor `F`, strain `ε`, resistance `R` (Ω). -/
def change (F ε R : K) : K := F * ε * R

/-- The checker's `changeQ` (over `ℚ`, in `Defs`) is `change`. -/
theorem changeQ_eq (F ε R : ℚ) :
    changeQ F ε R = change F ε R := rfl

/-- Strain read from the change `dR`. -/
def strain (F dR R : K) : K := dR / (F * R)

/-- The checker's `strainQ` (over `ℚ`, in `Defs`) is `strain`. -/
theorem strainQ_eq (F dR R : ℚ) :
    strainQ F dR R = strain F dR R := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Reading back the change gives the strain.** -/
theorem strain_change {F ε R : K} (hF : F ≠ 0) (hR : R ≠ 0) : strain F (change F ε R) R = ε := by
  unfold strain change
  field_simp

end StrainGauge

end Englib
