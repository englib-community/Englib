/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Polymerase chain reaction: definitions

The definitions of `Englib.IndustrialBiotech.PCR` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `310606`
-/

@[expose] public section

namespace Englib

namespace PCR

/-- Copies after `n` cycles. Over `Rat`, the model's `copies` (`copiesQ_eq`). -/
def copiesQ (N₀ e : Rat) (n : Nat) : Rat := N₀ * (1 + e) ^ n

end PCR

end Englib
