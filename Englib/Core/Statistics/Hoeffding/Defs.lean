/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Elementary.ExpInt.Defs

/-!
# Bounds on a mean from samples: definitions

The definitions of `Englib.Core.Statistics.Hoeffding` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib.Statistics.Hoeffding

/-- The number of steps of the grid on which samples are rounded, `2^32`: the sum of many
fractions with different denominators is then a sum of integers. -/
def gridSteps : Nat := 2 ^ 32

/-- The largest exponent used: a larger one is replaced by it, which only asks for more. It is
enough for every risk down to `e^-64`, about `1.6·10^-28`. -/
def exponentCap : Rat := 64

/-- The most terms of the exponential series that are added. -/
def seriesTerms : Nat := 300

/-- The place of `v` between `a` (0) and `b` (`gridSteps`), rounded up. -/
def place (a b v : Rat) : Int :=
  ((v - a) / (b - a) * gridSteps).ceil

/-- The sum of the places of the samples. -/
def total (a b : Rat) (xs : List Rat) : Int :=
  xs.foldl (fun s v => s + place a b v) 0

/-- The mean of the samples, each rounded up to the grid: never below the mean of the samples. -/
def meanUp (a b : Rat) (xs : List Rat) : Rat :=
  a + (b - a) * (total a b xs : Rat) / (gridSteps * xs.length)

/-- `2 n (t / (b − a))²`, rounded down to the grid and at most `exponentCap`. -/
def exponent (n : Nat) (a b t : Rat) : Rat :=
  let x : Rat := 2 * (n : Rat) * (t / (b - a)) ^ 2
  min (((x * gridSteps).floor : Rat) / gridSteps) exponentCap

/-- Whether a partial sum of the series of `e^x` reaches `target`: `term` is the term of index
`k` and `sum` the sum of the terms before it. -/
def reaches (x target : Rat) : Nat → Nat → Rat → Rat → Bool
  | 0, _, _, _ => false
  | fuel + 1, k, term, sum =>
    if target ≤ sum + term then true
    else reaches x target fuel (k + 1) (term * x / (k + 1 : Nat)) (sum + term)

/-- Whether the samples `xs`, all between `a` and `b`, show at risk `α` that the mean is below
`m`. -/
def shows (a b m α : Rat) (xs : List Rat) : Bool :=
  decide (a < b) && decide (0 < xs.length) && decide (0 < α) &&
    xs.all (fun v => decide (a ≤ v) && decide (v ≤ b)) &&
    decide (meanUp a b xs < m) &&
    reaches (exponent xs.length a b (m - meanUp a b xs)) (1 / α) seriesTerms 0 1 0

end Englib.Statistics.Hoeffding
