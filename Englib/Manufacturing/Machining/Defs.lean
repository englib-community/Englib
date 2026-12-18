/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Cutting metal: definitions

The definitions of `Englib.Manufacturing.Machining` that the checker runs (see there for what they
mean), without its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401406`
-/

@[expose] public section

namespace Englib

namespace Machining

/-- Cost of a part at the speed `v`: machine time `a / v` and tools `b v ^ k`. Over `Rat`, the
model's `cost` (`costQ_eq`); written by hand. -/
def costQ (a b : Rat) (k : Nat) (v : Rat) : Rat := a / v + b * v ^ k

end Machining

end Englib
