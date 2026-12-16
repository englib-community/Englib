/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Checking a trajectory with formulas: definitions

The definitions of `Englib.Core.ODE.Check` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace ODECheck

/-- Slope of the solver's line on a step from `a` to `b`. -/
def dir {n : Nat} (a b : Rat) (y0 y1 : Fin n → Rat) : Fin n → Rat :=
  fun j => (y1 j - y0 j) / (b - a)

/-- Lowest state values on a step, minus `r`. -/
def lowOf {n : Nat} (y0 y1 : Fin n → Rat) (r : Rat) : Fin n → Rat := fun j => min (y0 j) (y1 j) - r

/-- Highest state values on a step, plus `r`. -/
def highOf {n : Nat} (y0 y1 : Fin n → Rat) (r : Rat) : Fin n → Rat := fun j => max (y0 j) (y1 j) + r

/-- The error allowed on step `i`: the larger of the errors at its two ends. -/
def stepErr (E : Nat → Rat) (i : Nat) : Rat := max (E i) (E (i + 1))

/-- The limit check: on every step, the lowest value minus the error stays above `low j`, and the
highest value plus the error below `high j` (where given). -/
def LimitsOk {n : Nat} (N : Nat) (Y : Nat → Fin n → Rat) (E : Nat → Rat)
    (low high : Fin n → Option Rat) :
    Prop :=
  ∀ i < N, ∀ j : Fin n, (∀ l ∈ low j, l ≤ lowOf (Y i) (Y (i + 1)) (stepErr E i) j) ∧
    (∀ u ∈ high j, highOf (Y i) (Y (i + 1)) (stepErr E i) j ≤ u)

instance {n : Nat} (N : Nat) (Y : Nat → Fin n → Rat) (E : Nat → Rat)
    (low high : Fin n → Option Rat) :
    Decidable (LimitsOk N Y E low high) := by
  unfold LimitsOk; infer_instance

end ODECheck

end Englib
