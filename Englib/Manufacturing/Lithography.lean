/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Manufacturing.Lithography.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Optical lithography

A lithography tool prints features down to `k₁ w / NA` (Rayleigh), with the wavelength `w` and the
numerical aperture `NA`. The depth of focus is `k₂ w / NA²`. `k₁`, `k₂` depend on the process.

## Main definitions

* `Lithography.resolution`, `Lithography.depthOfFocus`.

## Main statements

* `Lithography.resolution_mono`: shorter wavelengths print finer features.
* `Lithography.tradeoff`: **`resolution² k₂ = k₁² w × depthOfFocus`**: at a given wavelength, finer
  features come with a shallower focus.

## Tags

microtechnology, lithography, Rayleigh, depth of focus

## Summary

- Contents: resolution and depth of focus in lithography
- Results: **finer resolution costs depth of focus**

## Field

ANZSRC 2020 `401410`
-/

@[expose] public section

namespace Englib

namespace Lithography

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Smallest printable feature. -/
def resolution (k₁ w NA : K) : K := k₁ * w / NA

/-- The checker's `resolutionQ` (over `ℚ`, in `Defs`) is `resolution`. -/
theorem resolutionQ_eq (k₁ w NA : ℚ) :
    resolutionQ k₁ w NA = resolution k₁ w NA := rfl

/-- Depth of focus. -/
def depthOfFocus (k₂ w NA : K) : K := k₂ * w / NA ^ 2

/-- The checker's `depthOfFocusQ` (over `ℚ`, in `Defs`) is `depthOfFocus`. -/
theorem depthOfFocusQ_eq (k₂ w NA : ℚ) :
    depthOfFocusQ k₂ w NA = depthOfFocus k₂ w NA := rfl

/-- Shorter wavelengths print finer features. -/
theorem resolution_mono {k₁ w w' NA : K} (hk : 0 ≤ k₁) (hNA : 0 < NA) (h : w ≤ w') :
    resolution k₁ w NA ≤ resolution k₁ w' NA :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hk) hNA.le

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Finer resolution costs depth of focus.** -/
theorem tradeoff (k₁ k₂ w : K) {NA : K} (hNA : NA ≠ 0) :
    resolution k₁ w NA ^ 2 * k₂ = k₁ ^ 2 * w * depthOfFocus k₂ w NA := by
  unfold resolution depthOfFocus
  field_simp

end Lithography

end Englib
