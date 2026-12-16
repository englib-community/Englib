/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Elementary.Exp.Defs
public import Englib.Core.Elementary.Trig.Defs
public import Englib.Core.Table.Defs
public import Englib.Core.Table.TwoInputs.Defs
public import Englib.Core.Table.CurveTwoInputs.Defs
public import Englib.Core.Interval.Defs

/-!
# Formulas with uncertain inputs: definitions

The definitions of `Englib.Core.Formula` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

/-- Formulas over numbered inputs. -/
inductive Formula where
  /-- Input number `i`. -/
  | var (i : Nat)
  /-- A rational constant. -/
  | const (q : Rat)
  /-- Sum. -/
  | add (a b : Formula)
  /-- Difference. -/
  | sub (a b : Formula)
  /-- Product. -/
  | mul (a b : Formula)
  /-- Quotient. -/
  | div (a b : Formula)
  /-- Opposite. -/
  | neg (a : Formula)
  /-- Whole power. -/
  | pow (a : Formula) (n : Nat)
  /-- Square root. -/
  | sqrt (a : Formula)
  /-- Exponential `eˣ`. -/
  | exp (a : Formula)
  /-- Natural logarithm. -/
  | log (a : Formula)
  /-- The number `π`. -/
  | pi
  /-- Sine (radians). -/
  | sin (a : Formula)
  /-- Cosine (radians). -/
  | cos (a : Formula)
  /-- A table of points `(x, y)` read at `a` by linear interpolation. -/
  | table (a : Formula) (pts : List (Rat × Rat))
  /-- A table of two inputs read at `(a, b)`: rows `(y, points along x)`, each row read at `a`
  by linear interpolation, then a straight line between rows at `b`. -/
  | table2 (a b : Formula) (rows : List (Rat × List (Rat × Rat)))
  /-- A table of points `(x, y, slope)` read at `a` on a smooth curve (cubic Hermite). -/
  | curve (a : Formula) (pts : List (Rat × Rat × Rat))
  /-- A table of two inputs read at `(a, b)` on smooth curves (`Englib.Core.Table.CurveTwoInputs`):
  rows `(y, values along x, slopes along y)`, each a curve table along `x`, and a cubic between
  rows. -/
  | curve2 (a b : Formula) (rows : List (Rat × List (Rat × Rat × Rat) × List (Rat × Rat × Rat)))
  /-- Arctangent (radians). -/
  | atan (a : Formula)
  /-- Arcsine (radians), for an argument in `[−1, 1]`. -/
  | asin (a : Formula)
  deriving Repr, Inhabited

namespace Formula

/-- A rational number at most `√a` (`10⁻⁹` below, for `a ≥ 0`). -/
def sqrtLo (a : Rat) : Rat := (Nat.sqrt (a * 10 ^ 18).floor.toNat : Rat) / 10 ^ 9

/-- A rational number at least `√b` (`10⁻⁹` above). -/
def sqrtHi (b : Rat) : Rat := (Nat.sqrt (-(-(b * 10 ^ 18)).floor).toNat + 1 : Rat) / 10 ^ 9

/-- Interval of a square root, checked by squaring the ends. -/
def sqrtI (I : Interval Rat) : Option (Interval Rat) :=
  if 0 ≤ I.lo ∧ 0 ≤ sqrtLo I.lo ∧ sqrtLo I.lo ^ 2 ≤ I.lo ∧ 0 ≤ sqrtHi I.hi ∧
      I.hi ≤ sqrtHi I.hi ^ 2 then some ⟨sqrtLo I.lo, sqrtHi I.hi⟩
  else none

/-- Centre of an interval, rounded down to 20 decimals (to keep the fractions small). -/
def center (I : Interval Rat) : Rat := ((I.lo + I.hi) / 2 * 10 ^ 20).floor / 10 ^ 20

/-- The interval `value ± (error + e)`, cut to `[−1, 1]` (`p` is the value and its error). -/
def trigAt (p : Rat × Rat) (e : Rat) : Interval Rat :=
  ⟨max (-1) (p.1 - (p.2 + e)), min 1 (p.1 + (p.2 + e))⟩

/-- Interval of `sin` or `cos`: the value at the centre, its error, plus the distance to the
ends (both functions change by at most the change of the angle), cut to `[−1, 1]`. -/
def trigI (approx : Rat → Rat × Rat) (I : Interval Rat) : Interval Rat :=
  trigAt (approx (center I)) (max (I.hi - center I) (center I - I.lo))

/-- Largest distance from the centre to an end. -/
def radius (I : Interval Rat) : Rat := max (I.hi - center I) (center I - I.lo)

/-- The interval `value ± error`. -/
def ball (p : Rat × Rat) : Interval Rat := ⟨p.1 - p.2, p.1 + p.2⟩

/-- Range of `cos h` for `|h| ≤ r`: `[1 − r²/2, 1]`. -/
def hcos (r : Rat) : Interval Rat := ⟨1 - r ^ 2 / 2, 1⟩

/-- Range of `sin h` for `|h| ≤ r`: `[−r, r]`. -/
def hsin (r : Rat) : Interval Rat := ⟨-r, r⟩

/-- The overlap of two intervals. -/
def meet (I J : Interval Rat) : Interval Rat := ⟨max I.lo J.lo, min I.hi J.hi⟩

/-- The range `I` is within the limits. -/
def Within (low high : Option Rat) (I : Interval Rat) : Prop :=
  (∀ l ∈ low, l ≤ I.lo) ∧ ∀ u ∈ high, I.hi ≤ u

instance (low high : Option Rat) (I : Interval Rat) : Decidable (Within low high I) := by
  unfold Within
  infer_instance

/-- The two halves of a range. -/
def halves (I : Interval Rat) : Interval Rat × Interval Rat :=
  (⟨I.lo, (I.lo + I.hi) / 2⟩, ⟨(I.lo + I.hi) / 2, I.hi⟩)

/-- The input with the widest range (a choice only; any choice is correct). -/
def widest (box : Array (Interval Rat)) : Nat :=
  ((List.range box.size).foldl (fun (best : Nat × Rat) i =>
    let w := (box.getD i ⟨0, 0⟩).hi - (box.getD i ⟨0, 0⟩).lo
    if best.2 < w then (i, w) else best) (0, -1)).1

end Formula

end Englib
