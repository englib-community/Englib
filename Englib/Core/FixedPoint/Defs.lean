/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

/-!
# Intervals of fixed-point numbers, rounded outward: definitions

The definitions of `Englib.Core.FixedPoint` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

/-- An interval `[lo / 2^p, hi / 2^p]`; the precision `p` is given to each operation. -/
structure Fix where
  /-- Lower end, times `2^p`. -/
  lo : Int
  /-- Upper end, times `2^p`. -/
  hi : Int

namespace Fix

/-- `a / d` rounded down (for `d > 0`). -/
def divDown (a d : Int) : Int := a / d

/-- `a / d` rounded up (for `d > 0`). -/
def divUp (a d : Int) : Int := -((-a) / d)

/-- The interval around a fraction `q`: `⌊q 2^p⌋` and `⌈q 2^p⌉`. -/
def ofRat (p : Nat) (q : Rat) : Fix := ⟨(q * (2 : Rat) ^ p).floor, (-(-(q * (2 : Rat) ^ p)).floor)⟩

/-- The interval `[a, a]` for a whole number `a`: `a 2^p` at both ends. -/
def ofInt (p : Nat) (a : Int) : Fix := ⟨a * 2 ^ p, a * 2 ^ p⟩

/-- Sum (exact). -/
def add (I J : Fix) : Fix := ⟨I.lo + J.lo, I.hi + J.hi⟩

/-- Product by an integer `w` (exact). -/
def scale (w : Int) (I : Fix) : Fix := if 0 ≤ w then ⟨w * I.lo, w * I.hi⟩ else ⟨w * I.hi, w * I.lo⟩

/-- Product, rounded outward: the smallest and largest of the four products of ends, divided by
`2^p` (rounded down and up). -/
def mul (p : Nat) (I J : Fix) : Fix :=
  let a := I.lo * J.lo
  let b := I.lo * J.hi
  let c := I.hi * J.lo
  let d := I.hi * J.hi
  ⟨divDown (min (min a b) (min c d)) (2 ^ p), divUp (max (max a b) (max c d)) (2 ^ p)⟩

/-- Quotient by a whole number `n > 0`, rounded outward. -/
def divNat (I : Fix) (n : Nat) : Fix := ⟨divDown I.lo n, divUp I.hi n⟩

end Fix

end Englib

