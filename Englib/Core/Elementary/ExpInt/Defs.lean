/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

/-!
# Quick bounds for the exponential, in integers: definitions

The definitions of `Englib.Core.Elementary.ExpInt` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace ExpInt

/-- The bits after the point of the numbers used. -/
def bits : Nat := 100

/-- The number 1 on the grid. -/
def one : Int := 2 ^ bits

/-- The number of terms of the series. -/
def terms : Nat := 26

/-- The quotient rounded up, for a divisor above 0. -/
def cdiv (a b : Int) : Int := -((-a) / b)

/-- The series of `e^r` for `r` on the grid, by Horner's rule from its term `n`, rounded down. -/
def serLo (r : Int) : Nat → Int → Int
  | 0, p => p
  | n + 1, p => serLo r n (one + r * p / ((n + 1 : Nat) * one))

/-- The same, rounded up. -/
def serHi (r : Int) : Nat → Int → Int
  | 0, p => p
  | n + 1, p => serHi r n (one + cdiv (r * p) ((n + 1 : Nat) * one))

/-- `p` squared `k` times, rounded down. -/
def sqLo : Nat → Int → Int
  | 0, p => p
  | k + 1, p => sqLo k (p * p / one)

/-- `p` squared `k` times, rounded up. -/
def sqHi : Nat → Int → Int
  | 0, p => p
  | k + 1, p => sqHi k (cdiv (p * p) one)

/-- How many times `x` is halved to be at most 1. -/
def halvings (x : Rat) : Nat := if x ≤ 1 then 0 else x.ceil.toNat.log2 + 1

/-- A lower bound of `e^x` for `x ≥ 0`, on the grid. -/
def lo (x : Rat) : Int :=
  let k := halvings x
  sqLo k (serLo (x.num * one / ((x.den * 2 ^ k : Nat) : Int)) terms one)

/-- An upper bound of `e^x` for `x ≥ 0`, on the grid. -/
def hi (x : Rat) : Int :=
  let k := halvings x
  sqHi k (serHi (cdiv (x.num * one) ((x.den * 2 ^ k : Nat) : Int)) terms (2 * one))

/-- **A fraction below `e^q`**: `1 / e^(−q)` for `q < 0`. -/
def expLo (q : Rat) : Rat :=
  if 0 ≤ q then (lo q : Rat) / one else (one : Rat) / hi (-q)

/-- **A fraction above `e^q`**: `1 / e^(−q)` for `q < 0`. -/
def expHi (q : Rat) : Rat :=
  if 0 ≤ q then (hi q : Rat) / one else (one : Rat) / lo (-q)

end ExpInt

end Englib
