/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Practice.UncertaintyBudget.Defs

/-!
# Calibration chains: definitions

The definitions of `Englib.Practice.CalibrationChain` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.CalibrationChain

/-- `s₀² + … + sₖ²`. Over `Rat`, the model's `upTo` (`upToQ_eq`). -/
def upToQ (s : Nat → Rat) (k : Nat) : Rat :=
  (List.ofFn fun (j : Fin (k + 1)) => (fun j : Nat => s j ^ 2) j).sum

/-- **The exact check**: the coverage factor is not negative, and at every step `k < n` with a
limit `L`, `L ≥ 0` and `c² upTo s k ≤ L²`. Over `Rat`, the model's `Check` (`CheckQ_eq`). -/
def CheckQ (n : Nat) (s : Nat → Rat) (c : Rat) (limit : Nat → Option Rat) : Prop :=
  0 ≤ c ∧ ∀ k ∈ List.range n, ∀ L ∈ limit k, 0 ≤ L ∧ c ^ 2 * upToQ s k ≤ L ^ 2

instance (n : Nat) (s : Nat → Rat) (c : Rat) (limit : Nat → Option Rat) :
    Decidable (CheckQ n s c limit) := by
  unfold CheckQ; infer_instance

/-- The check as a plain loop, fast on long chains. `acc k` is the running total
`s₀² + … + sₖ²`, checked step by step. -/
def checkB (n : Nat) (s : Nat → Rat) (c : Rat) (limit : Nat → Option Rat)
    (acc : Nat → Rat) : Bool :=
  decide (0 ≤ c) && (List.range n).all fun k =>
    decide (acc k = (if k = 0 then 0 else acc (k - 1)) + s k ^ 2) &&
      (limit k).all fun L => decide (0 ≤ L) && decide (c ^ 2 * acc k ≤ L ^ 2)

end Englib.CalibrationChain
