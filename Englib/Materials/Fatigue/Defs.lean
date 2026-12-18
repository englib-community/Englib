/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Validity.Defs

/-!
# Fatigue of metals: definitions

The definitions of `Englib.Materials.Fatigue` that the checker runs (see there for what they
mean), without its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401699`
-/

@[expose] public section

namespace Englib

namespace Fatigue

/-- Test curve: life `C / S ^ m`. -/
structure Curve where
  /-- Constant. -/
  C : Rat
  /-- Slope. -/
  m : Nat

/-- Number of cycles that the stress range `S` allows. -/
def Curve.life (c : Curve) (S : Rat) : Rat := c.C / S ^ c.m

/-- Damage of a history of `(stress range, cycles)`. -/
def damage (c : Curve) (history : List (Rat × Rat)) : Rat :=
  (history.map fun x => x.2 / c.life x.1).sum

/-- **Exact check**: every stress in the range of the tests, and damage within the limit. -/
def Check (c : Curve) (tests : List Validity.Point) (others : Validity.Point)
    (history : List (Rat × Rat)) (limit : Rat) : Prop :=
  (0 < c.C ∧ history ≠ []) ∧
  (∀ x ∈ history, 0 < x.1 ∧ 0 ≤ x.2 ∧ Validity.InHull tests (("stress", x.1) :: others)) ∧
  damage c history ≤ limit

instance decidableCheck (c : Curve) (tests : List Validity.Point) (others : Validity.Point)
    (history : List (Rat × Rat)) (limit : Rat) : Decidable
        (Check c tests others history limit) := by
  unfold Check; infer_instance

end Fatigue

end Englib
