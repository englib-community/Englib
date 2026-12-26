/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Elementary.ExpInt.Defs

/-!
# Randomized smoothing: definitions

The definitions of `Englib.Core.Statistics.Smoothing` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Smoothing

/-- A fraction above `1 / √(2 π)`. -/
def invSqrtTwoPi : Rat := 3989422804014327 / 10 ^ 16

/-- A fraction above the integral of `e^(−x²/2)` over the cell number `i` of width `h` from 0: with
`m` its middle, `e^(−m²/2) (h + m² h³ / 12)`, rounded up to a multiple of `2^(−80)`. -/
def cellUp (h : Rat) (i : Nat) : Rat :=
  let m := (2 * i + 1) * h / 2
  let v := ExpInt.expHi (-(m ^ 2 / 2)) * (h + m ^ 2 * h ^ 3 / 12)
  (-((-(v * 2 ^ 80)).floor : Rat)) / 2 ^ 80

/-- The sum of the first `n` cells. -/
def cellsUp (h : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => cellsUp h n + cellUp h n

/-- **A fraction above `Φ(c)`** for `c ≥ 0`, from `n` cells (`none` if `c < 0` or if there are too
few cells). -/
def PhiUp (n : Nat) (c : Rat) : Option Rat :=
  if 0 ≤ c ∧ 0 < n ∧ c ^ 2 ≤ 2 * n then
    some (1 / 2 + invSqrtTwoPi * cellsUp (c / n) n)
  else none

end Smoothing

end Englib
