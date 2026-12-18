/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Neutron generations in a multiplying medium: definitions

The definitions of `Englib.Resources.Nuclear.Multiplication` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401906`
-/

@[expose] public section

namespace Englib

namespace Nuclear

/-- Neutrons in generation `t`: factor `k`, source `s` per generation, `n₀` at the start.
Over `Rat`, the model's `generation` (`generationQ_eq`). -/
def generationQ (k s n₀ : Rat) : Nat → Rat
  | 0 => n₀
  | t + 1 => k * generationQ k s n₀ t + s

variable {k s n₀ m : Rat}

end Nuclear

end Englib
