/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Availability: the share of the time a system works: definitions

The definitions of `Englib.Practice.Availability` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.Availability

/-- **Availability of one part**: `MTBF / (MTBF + MTTR)`. -/
def unit (mtbf mttr : Rat) : Rat := mtbf / (mtbf + mttr)

/-- **Availability of a group** of `c` copies of availability `a`, needing one: `1 − (1 − a)ᶜ`. -/
def group (a : Rat) (c : Nat) : Rat := 1 - (1 - a) ^ c

end Englib.Availability
