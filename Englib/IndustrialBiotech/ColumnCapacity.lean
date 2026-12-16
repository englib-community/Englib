/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.IndustrialBiotech.ColumnCapacity.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Chromatography column capacity

A column of the volume `V` packed with a resin of the dynamic binding capacity `q`, loaded to the
fraction `f` of it, binds `f q V` of product. A larger column binds more.

## Main definitions

* `ColumnCapacity.load`.

## Main statements

* `ColumnCapacity.load_mono`: **a larger column binds more**.

## Implementation notes

The dynamic binding capacity at the residence time used; it falls with faster flow and with
resin ageing.

## Tags

chromatography, dynamic binding capacity, column sizing, purification

## Summary

- Contents: product a column can bind
- Results: **a larger column binds more**

## Field

ANZSRC 2020 `310602`
-/

@[expose] public section

namespace Englib

namespace ColumnCapacity

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Product bound (g): fraction `f` of the capacity used, capacity `q` (g/L), volume `V` (L). -/
def load (f q V : K) : K := f * q * V

/-- The checker's `loadQ` (over `ℚ`, in `Defs`) is `load`. -/
theorem loadQ_eq (f q V : ℚ) :
    loadQ f q V = load f q V := rfl

/-- **A larger column binds more.** -/
theorem load_mono {f q V V' : K} (hfq : 0 ≤ f * q) (h : V ≤ V') : load f q V ≤ load f q V' :=
  mul_le_mul_of_nonneg_left h hfq

end ColumnCapacity

end Englib
