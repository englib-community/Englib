/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Separating a mixture into vapour and liquid: definitions

The definitions of `Englib.Chemical.Flash` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400409`
-/

@[expose] public section

namespace Englib

namespace Flash

variable {n : Nat}

/-- A feed with exact data and a claimed bracket of the share of vapour. -/
structure Feed (n : Nat) where
  /-- Fractions. -/
  z : Fin n → Rat
  /-- Equilibrium numbers. -/
  k : Fin n → Rat
  /-- Lower end of the bracket. -/
  lo : Rat
  /-- Upper end of the bracket. -/
  hi : Rat

/-- Rachford-Rice function. Over `Rat`, the model's `residual` (`residualQ_eq`); written by
hand. -/
def residualQ {n : Nat} (z k : Fin n → Rat) (v : Rat) : Rat :=
  (List.ofFn fun i => z i * (k i - 1) / (1 + v * (k i - 1))).sum

namespace Feed

variable {n : Nat} (c : Feed n)

/-- **Exact check**. Over `Rat`, the model's `Feed.Check` (`Feed.CheckQ_eq`); written by hand. -/
def CheckQ : Prop :=
  (∀ i, 0 ≤ c.z i ∧ 0 < c.k i) ∧ (List.ofFn c.z).sum = 1 ∧ 0 ≤ c.lo ∧ c.lo ≤ c.hi ∧ c.hi ≤ 1 ∧
    (∃ i, 0 < c.z i ∧ c.k i ≠ 1) ∧ 0 ≤ residualQ c.z c.k c.lo ∧ residualQ c.z c.k c.hi ≤ 0

instance decidableCheckQ : Decidable c.CheckQ := by unfold CheckQ; infer_instance

end Feed

end Flash

end Englib

