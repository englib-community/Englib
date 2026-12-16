/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: fixed-point intervals and the bounds of sine and cosine

`Englib.Core.FixedPoint` and `TrigBounds.sinCos`: the intervals hold the exact results, and the
bounds of `sin` and `cos`, computed on them, stay as tight as before (about `10⁻¹⁹`).
-/

open Englib

/-- The lower end of a fixed-point interval as a fraction. -/
def fixLo (I : Fix) : ℚ := (I.lo : ℚ) / 2 ^ TrigBounds.prec

/-- The upper end of a fixed-point interval as a fraction. -/
def fixHi (I : Fix) : ℚ := (I.hi : ℚ) / 2 ^ TrigBounds.prec

-- A third, times a seventh, over five: the exact result lies in the rounded interval, which is
-- a few steps of the grid wide.
#guard
  let p := TrigBounds.prec
  let I := Fix.divNat (Fix.mul p (Fix.ofRat p (1 / 3)) (Fix.ofRat p (-1 / 7))) 5
  fixLo I ≤ -1 / 105 ∧ -1 / 105 ≤ fixHi I ∧ fixHi I - fixLo I < 4 / 2 ^ p

-- A product with a negative factor and a sum.
#guard
  let p := TrigBounds.prec
  let I := Fix.add (Fix.mul p (Fix.ofRat p (-5 / 2)) (Fix.ofRat p (2 / 3))) (Fix.ofInt p 2)
  fixLo I ≤ 1 / 3 ∧ 1 / 3 ≤ fixHi I

-- Scaling by a negative integer swaps the ends.
#guard
  let p := TrigBounds.prec
  let I := Fix.scale (-3) (Fix.ofRat p (1 / 7))
  fixLo I ≤ -3 / 7 ∧ -3 / 7 ≤ fixHi I

-- `sin (π/6) = 1/2` and `cos 0 = 1` lie within the bounds, which are tighter than `10⁻¹⁸`.
#guard
  let c := TrigBounds.piLo / 6
  TrigBounds.sinLo c ≤ 1 / 2 ∧ 1 / 2 - 1 / 10 ^ 18 ≤ TrigBounds.sinLo c ∧
    TrigBounds.sinHi c - TrigBounds.sinLo c < 1 / 10 ^ 18
#guard TrigBounds.cosLo 0 ≤ 1 ∧ 1 ≤ TrigBounds.cosHi 0 ∧
  TrigBounds.cosHi 0 - TrigBounds.cosLo 0 < 1 / 10 ^ 18

-- An angle of several turns (100 radians): still within `10⁻¹⁶` (the error of `piLo` is
-- counted once per turn). `sin 100 ≈ −0.50636564110975879`.
#guard TrigBounds.sinLo 100 ≤ -50636564110975879 / 10 ^ 17 + 1 / 10 ^ 16 ∧
  -50636564110975879 / 10 ^ 17 - 1 / 10 ^ 16 ≤ TrigBounds.sinHi 100 ∧
  TrigBounds.sinHi 100 - TrigBounds.sinLo 100 < 1 / 10 ^ 15

-- The numbers stay short: the bounds have denominators of at most `2¹⁰⁰`.
#guard (TrigBounds.sinLo (37 / 100)).den ≤ 2 ^ 100
#guard (TrigBounds.cosHi (37 / 100)).den ≤ 2 ^ 100
