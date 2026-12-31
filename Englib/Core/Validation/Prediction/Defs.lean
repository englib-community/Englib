/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

/-!
# One prediction with its errors: definitions

The definitions of `Englib.Core.Validation.Prediction` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib.Prediction

/-- How an input acts on a linear model. -/
inductive Role where
  /-- The whole load is proportional to it: so is the answer. -/
  | load
  /-- The whole coefficient (a conductivity, a stiffness) is proportional to it: the answer is
  inversely proportional. -/
  | coefficient
  deriving DecidableEq, Repr, Inhabited

/-- An input: how it acts, and its value in the numerical problem that was solved. -/
structure Input where
  /-- How it acts. -/
  role : Role
  /-- Its value in the numerical problem. -/
  ref : Rat
  deriving Repr, Inhabited

/-- The range of the factor of one input, for values from `b.1` to `b.2` (above 0). -/
def Input.factorIn (i : Input) (b : Rat × Rat) : Rat × Rat :=
  match i.role with
  | .load => (b.1 / i.ref, b.2 / i.ref)
  | .coefficient => (i.ref / b.2, i.ref / b.1)

/-- The product of two ranges above 0. -/
def mulPos (p q : Rat × Rat) : Rat × Rat := (p.1 * q.1, p.2 * q.2)

/-- The range of the product of the factors of all inputs, over the box `B`. -/
def factors {n : Nat} (I : Fin n → Input) (B : Fin n → Rat × Rat) : Rat × Rat :=
  (List.finRange n).foldr (fun j acc => mulPos ((I j).factorIn (B j)) acc) (1, 1)

/-- Every reference value and every value in the box is above 0, and the ranges are in order. -/
def boxOk {n : Nat} (I : Fin n → Input) (B : Fin n → Rat × Rat) : Bool :=
  (List.finRange n).all fun j =>
    decide (0 < (I j).ref) && decide (0 < (B j).1) && decide ((B j).1 ≤ (B j).2)

/-- The range of `s * Q` for `Q` in the range `q`. -/
def scaled (s : Rat) (q : Rat × Rat) : Rat × Rat :=
  if 0 ≤ s then (s * q.1, s * q.2) else (s * q.2, s * q.1)

/-- The range of `Q * F` for `Q` in the range `q` and `F` in the range `f`, above 0. -/
def times (q f : Rat × Rat) : Rat × Rat :=
  (min (q.1 * f.1) (q.1 * f.2), max (q.2 * f.1) (q.2 * f.2))

/-- The range of the exact model over the box `B`, from the range `q` of its exact answer in the
numerical problem and the factor `s` from that answer to the quantity predicted. -/
def modelIn {n : Nat} (I : Fin n → Input) (s : Rat) (q : Rat × Rat) (B : Fin n → Rat × Rat) :
    Rat × Rat :=
  times (scaled s q) (factors I B)

/-- The range `m`, widened by `e` on both sides, is within the limits given. -/
def meets (m : Rat × Rat) (e : Rat) (low high : Option Rat) : Bool :=
  low.all (fun l => decide (l ≤ m.1 - e)) && high.all (fun h => decide (m.2 + e ≤ h))

end Englib.Prediction
