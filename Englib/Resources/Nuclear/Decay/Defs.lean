/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Waiting for radioactivity to decay below a limit: definitions

The definitions of `Englib.Resources.Nuclear.Decay` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401906`
-/

@[expose] public section

namespace Englib.Decay

/-- What is left of `A₀` after `t`, counting whole half-lives only: `A₀ / 2^⌊t/T⌋`.
Over `Rat`, the model's `leftBound` (`leftBoundQ_eq`). -/
def leftBoundQ (A₀ T t : Rat) : Rat := A₀ / 2 ^ (t / T).floor.toNat

end Englib.Decay
