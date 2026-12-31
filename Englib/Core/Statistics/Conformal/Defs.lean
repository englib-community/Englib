/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

/-!
# Conformal prediction: definitions

The definitions of `Englib.Core.Statistics.Conformal` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Statistics

/-- How many scores of the list are at most `q`. -/
def countLe (l : List Rat) (q : Rat) : Nat := l.countP fun s => decide (s ≤ q)

/-- How many scores of the list are strictly below `x`: the rank of `x` among them, from 0. -/
def countLt (l : List Rat) (x : Rat) : Nat := l.countP fun s => decide (s < x)

/-- The rank of the conformal threshold among `n` calibration scores, for a miscoverage `α`:
`⌈(n + 1) (1 − α)⌉`, counted from 1 (the threshold is the score of that rank, from the
smallest). *A Gentle Introduction to Conformal Prediction and Distribution-Free Uncertainty
Quantification*, arXiv:2107.07511. Zero when the product is not positive. -/
def conformalRank (n : Nat) (α : Rat) : Nat := (((n : Rat) + 1) * (1 - α)).ceil.toNat

/-- The prediction set of an item: the labels (positions in the list, from 0) whose score is at
most the threshold `q`, in increasing order. -/
def predictionSet (scores : List Rat) (q : Rat) : List Nat :=
  (scores.zipIdx.filter fun p => decide (p.1 ≤ q)).map fun p => p.2

/-- The number of errors in a list of outcomes: the entries that are not `0` (an outcome is `0`
for a correct item and `1` for an error). -/
def errorCount (outcomes : List Nat) : Nat := outcomes.countP fun o => o != 0

end Statistics

end Englib
