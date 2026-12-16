/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# When a casting freezes (Chvorinov): definitions

The definitions of `Englib.Manufacturing.Casting` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401408`
-/

@[expose] public section

namespace Englib

namespace Casting

/-- Modulus (m): volume `V` (m³) over cooling area `A` (m²).
Over `Rat`, the model's `modulus` (`modulusQ_eq`). -/
def modulusQ (V A : Rat) : Rat := V / A

/-- Solidification time (s): mould constant `B` (s/m²), modulus `M` (m).
Over `Rat`, the model's `time` (`timeQ_eq`). -/
def timeQ (B M : Rat) : Rat := B * M ^ 2

end Casting

end Englib
