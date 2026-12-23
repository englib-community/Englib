/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Float.Defs

/-!
# Errors accumulated over the steps of a repeated computation: definitions

The definitions of `Englib.Core.Accumulation` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Accumulation

/-- `k` more steps of the bound `e' = L e + δ` from `e`, each rounded up (`Float.upQ`, to keep
the numbers short): the largest bound met, at least `m`. -/
def horizonUp (L δ : Rat) : Nat → Rat → Rat → Rat
  | 0, _, m => m
  | k + 1, e, m =>
    let e' := Float.upQ (L * e + δ)
    horizonUp L δ k e' (max m e')

/-- The bound at every step when `L < 1`: `max e₀ (δ / (1 − L))`, which one step keeps. -/
def foreverBound (L δ e0 : Rat) : Rat := max e0 (δ / (1 - L))

/-- The checker's bound on an error `e` with `e₀` at the start and `e' ≤ L e + δ` at each step:
over `steps` steps, or at every step if `steps` is not given (then `L < 1` is needed). `none` if
`L`, `δ` or `e₀` is negative, or without `steps` if `L ≥ 1`. -/
def accumUp (L δ e0 : Rat) (steps : Option Nat) : Option Rat :=
  if 0 ≤ L ∧ 0 ≤ δ ∧ 0 ≤ e0 then
    match steps with
    | some k => some (horizonUp L δ k e0 e0)
    | none => if L < 1 then some (foreverBound L δ e0) else none
  else none

end Accumulation

end Englib
