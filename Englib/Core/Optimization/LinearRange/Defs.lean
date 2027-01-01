/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

@[expose] public section

/-!
# Ranges forced by linear limits: definitions

The definitions of `Englib.Core.Optimization.LinearRange` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.
-/

namespace Englib.LinearRange

/-- A linear expression: pairs of the index of an unknown and its coefficient. -/
abbrev Terms := List (Nat × Rat)

/-- A limit on a linear expression, from below, from above or both. -/
structure Row where
  /-- The expression. -/
  terms : Terms
  /-- The least value it may take, if any. -/
  low : Option Rat
  /-- The greatest value it may take, if any. -/
  high : Option Rat

/-- The value of an expression at the unknowns `x`. -/
def value (x : Nat → Rat) : Terms → Rat
  | [] => 0
  | t :: ts => t.2 * x t.1 + value x ts

/-- Whether `v` meets the limits of `r`. -/
def Row.admits (r : Row) (v : Rat) : Bool :=
  (match r.low with | some l => decide (l ≤ v) | none => true) &&
  (match r.high with | some h => decide (v ≤ h) | none => true)

/-- The sum of the run of the unknown `j`, whose sum so far is `s`, and of what follows is zero in
every unknown: for terms sorted by unknown. -/
def zeroRuns (j : Nat) (s : Rat) : Terms → Bool
  | [] => s == 0
  | t :: ts =>
    if t.1 = j then zeroRuns j (s + t.2) ts
    else s == 0 && zeroRuns t.1 t.2 ts

/-- Whether the coefficients of every unknown add up to zero. -/
def cancels (ts : Terms) : Bool :=
  match ts.mergeSort (fun a b => a.1 ≤ b.1) with
  | [] => true
  | t :: rest => zeroRuns t.1 t.2 rest

/-- The limit of `r` that a multiplier `y` uses: the lower one if `y` is positive, the upper one
if `y` is negative. -/
def Row.side (r : Row) (y : Rat) : Option Rat :=
  if 0 ≤ y then r.low else r.high

/-- The rows `using` multiplies, added up: the terms of the sum and the least value it may take.
`none` when a row does not exist or has no limit on the side used. -/
def combine (rows : Array Row) : List (Nat × Rat) → Option (Terms × Rat)
  | [] => some ([], 0)
  | (i, y) :: rest =>
    match rows[i]? with
    | none => none
    | some r =>
      match r.side y, combine rows rest with
      | some b, some (ts, s) => some (r.terms.map (fun t => (t.1, y * t.2)) ++ ts, y * b + s)
      | _, _ => none

/-- The expression `c` with the sign of every coefficient changed. -/
def negate (c : Terms) : Terms := c.map fun t => (t.1, -t.2)

/-- Whether the multipliers `using` show that `c` is at least `bound` wherever their rows are met:
the rows add up to `c`, and their limits to at least `bound`. -/
def atLeast (rows : Array Row) (c : Terms) («using» : List (Nat × Rat)) (bound : Rat) : Bool :=
  match combine rows «using» with
  | some (ts, s) => cancels (ts ++ negate c) && decide (bound ≤ s)
  | none => false

end Englib.LinearRange
