/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Factor of safety and margin: definitions

The definitions of `Englib.Practice.Margin` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401003`
-/

@[expose] public section

namespace Englib

namespace Margin

/-- Factor of safety: capacity `C` over demand `D`.
Over `Rat`, the model's `factor` (`factorQ_eq`). -/
def factorQ (C D : Rat) : Rat := C / D

/-- Margin of safety. Over `Rat`, the model's `margin` (`marginQ_eq`). -/
def marginQ (C D : Rat) : Rat := factorQ C D - 1

/-- Utilization: demand over capacity. Over `Rat`, the model's `utilization` (`utilizationQ_eq`). -/
def utilizationQ (C D : Rat) : Rat := D / C

end Margin

end Englib
