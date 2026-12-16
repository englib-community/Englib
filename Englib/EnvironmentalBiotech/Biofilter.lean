/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.EnvironmentalBiotech.Biofilter.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Biofilter loading

A biofilter of bed volume `V` treating the gas flow `Q` gives the empty-bed residence time
`V / Q` and receives the mass loading `Q C₀ / V`, which is the inlet concentration over the
residence time.

## Main definitions

* `Biofilter.residence`.
* `Biofilter.loading`.

## Main statements

* `Biofilter.loading_eq`: **the loading is the concentration over the residence time**.

## Implementation notes

Design values for the residence time and the elimination capacity come from the method used and
tests on the compound; moisture and temperature matter too.

## Tags

biofilter, empty-bed residence time, mass loading, odour

## Summary

- Contents: residence time and loading of a biofilter
- Results: **the loading is the concentration over the residence time**

## Field

ANZSRC 2020 `410303`
-/

@[expose] public section

namespace Englib

namespace Biofilter

variable {K : Type} [Field K]

/-- Empty-bed residence time (s): bed `V` (m³), flow `Q` (m³/s). -/
def residence (V Q : K) : K := V / Q

/-- The checker's `residenceQ` (over `ℚ`, in `Defs`) is `residence`. -/
theorem residenceQ_eq (V Q : ℚ) :
    residenceQ V Q = residence V Q := rfl

/-- Mass loading (g/(m³ s)): inlet concentration `C₀` (g/m³). -/
def loading (Q C₀ V : K) : K := Q * C₀ / V

/-- The checker's `loadingQ` (over `ℚ`, in `Defs`) is `loading`. -/
theorem loadingQ_eq (Q C₀ V : ℚ) :
    loadingQ Q C₀ V = loading Q C₀ V := rfl

/-- **The loading is the concentration over the residence time.** -/
theorem loading_eq {Q C₀ V : K} (hQ : Q ≠ 0) (hV : V ≠ 0) :
    loading Q C₀ V = C₀ / residence V Q := by
  unfold loading residence
  field_simp

end Biofilter

end Englib
