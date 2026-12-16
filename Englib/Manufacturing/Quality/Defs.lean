/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Quality control: definitions

The definitions of `Englib.Manufacturing.Quality` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401409`
-/

@[expose] public section

namespace Englib

namespace Quality

section Field

end Field

section Order

end Order

/-- Sampling plan. -/
structure Plan where
  /-- Size of the sample. -/
  size : Nat
  /-- Number of bad parts still accepted. -/
  allowed : Nat
  /-- Share of bad parts in a good batch. -/
  good : Rat
  /-- Largest chance to refuse a good batch. -/
  refuse : Rat
  /-- Share of bad parts in a bad batch. -/
  bad : Rat
  /-- Largest chance to accept a bad batch. -/
  miss : Rat

namespace Plan

variable (c : Plan)

/-- The inputs are in their meaning. -/
def Sound : Prop := 0 ≤ c.good ∧ c.good ≤ 1 ∧ 0 ≤ c.bad ∧ c.bad ≤ 1

instance decidableSound : Decidable c.Sound := by unfold Sound; infer_instance

variable {c}

end Plan

end Quality

end Englib
