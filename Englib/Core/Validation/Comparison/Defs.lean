/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# The validation comparison: comparison error, validation uncertainty, model error: definitions

The definitions of `Englib.Core.Validation.Comparison` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Comparison

/-- How the three uncertainties combine into `U_val` (Roache 2017). -/
inductive Aggregation where
  /-- Root-sum-square of the three, Eq. (3). -/
  | rss
  /-- `U_num` added to the root-sum-square of the other two, Eq. (4). -/
  | roache2017
  deriving DecidableEq, Repr

/-- The part of `U_val` outside the square root: `0` for `rss`, `U_num` for `roache2017`. -/
def offset : Aggregation → Rat → Rat
  | .rss, _ => 0
  | .roache2017, un => un

/-- The argument of the square root of `U_val`. -/
def radicand : Aggregation → Rat → Rat → Rat → Rat
  | .rss, un, ui, ud => un ^ 2 + ui ^ 2 + ud ^ 2
  | .roache2017, _, ui, ud => ui ^ 2 + ud ^ 2

/-- Roache's provisional factor of case 1A: `|E| ≥ 7 U_val` (Roache 2017, Eq. (8)); "a factor
of 10 would be unnecessarily conservative", 5 "possibly sufficient". -/
def case1AFactor : Rat := 7

/-- The decidable form of `U_val ≤ b`. -/
def UValLe (agg : Aggregation) (un ui ud b : Rat) : Prop :=
  0 ≤ b - offset agg un ∧ radicand agg un ui ud ≤ (b - offset agg un) ^ 2

instance (agg : Aggregation) (un ui ud b : Rat) : Decidable (UValLe agg un ui ud b) := by
  unfold UValLe; infer_instance

end Comparison

end Englib

