/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

/-!
# The validation comparison: comparison error, validation uncertainty, model error: definitions

The definitions of `Englib.Core.Validation.Comparison` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Comparison

/-- How the three uncertainties combine into `U_val` (Roache 2017, Eqs. (3) and (4)). -/
inductive Aggregation where
  /-- Root-sum-square of the three. -/
  | rss
  /-- `U_num` added to the root-sum-square of the other two. -/
  | conservative
  deriving DecidableEq, Repr

/-- The part of `U_val` outside the square root: `0` for `rss`, `U_num` for `conservative`. -/
def offset : Aggregation → Rat → Rat
  | .rss, _ => 0
  | .conservative, un => un

/-- The argument of the square root of `U_val`. -/
def radicand : Aggregation → Rat → Rat → Rat → Rat
  | .rss, un, ui, ud => un ^ 2 + ui ^ 2 + ud ^ 2
  | .conservative, _, ui, ud => ui ^ 2 + ud ^ 2

/-- The provisional factor of case 1A: `|E| ≥ 7 U_val` (Roache 2017, Eq. (8); a factor of 10
would be needlessly conservative, and 5 possibly sufficient; restated in the public paper
SAND2020-3788C, page 5). -/
def case1AFactor : Rat := 7

/-- The decidable form of `U_val ≤ b`. -/
def UValLe (agg : Aggregation) (un ui ud b : Rat) : Prop :=
  0 ≤ b - offset agg un ∧ radicand agg un ui ud ≤ (b - offset agg un) ^ 2

instance (agg : Aggregation) (un ui ud b : Rat) : Decidable (UValLe agg un ui ud b) := by
  unfold UValLe; infer_instance

end Comparison

end Englib

