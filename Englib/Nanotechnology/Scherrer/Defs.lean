/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Crystal size from an X-ray peak (Scherrer): definitions

The definitions of `Englib.Nanotechnology.Scherrer` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401808`
-/

@[expose] public section

namespace Englib

namespace Scherrer

/-- Crystal size (m): shape factor `k`, wavelength `w` (m), width `β` (rad), `cθ = cos θ`.
Over `Rat`, the model's `size` (`sizeQ_eq`). -/
def sizeQ (k w β cθ : Rat) : Rat := k * w / (β * cθ)

end Scherrer

end Englib
