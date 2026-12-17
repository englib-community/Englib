/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Formula.MeanValue.Defs

/-!
# Fewer inputs to cut: pinning inputs at an end of their range: definitions

The definitions of `Englib.Core.Formula.Pin` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Formula

/-- The end of the range `I` where an input is pinned: for a rising formula (`up`) the low end
when checking a lower limit, the high end when checking an upper one; the other way round for a
falling formula. -/
def pinVal (toMin up : Bool) (I : Interval Rat) : Rat := if toMin = up then I.lo else I.hi

/-- The logarithm of a formula, with products turned into sums: `log (a b) = log a + log b`,
`log (a / b) = log a − log b`, `log (aⁿ) = n log a`, `log (exp a) = a`, `log √a = (log a) / 2`.
Any other part `g` becomes `log g`. Where its range exists, every logarithm in it has a positive
argument, so the formula is positive and this is its logarithm (`eval_logOf`). -/
def logOf : Formula → Formula
  | mul a b => add (logOf a) (logOf b)
  | div a b => sub (logOf a) (logOf b)
  | pow a n => mul (const n) (logOf a)
  | exp a => a
  | sqrt a => div (logOf a) (const 2)
  | f => log f

end Formula

end Englib
