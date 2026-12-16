/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Forward exchange rates (covered interest parity): definitions

The definitions of `Englib.Finance.Parity` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `350207`
-/

@[expose] public section

namespace Englib

namespace Parity

/-- Forward rate. Over `Rat`, the model's `forward` (`forwardQ_eq`). -/
def forwardQ (S i j : Rat) : Rat := S * (1 + i) / (1 + j)

/-- Home currency after investing one unit abroad at `j` and converting back at `F`.
Over `Rat`, the model's `abroad` (`abroadQ_eq`). -/
def abroadQ (S j F : Rat) : Rat := 1 / S * (1 + j) * F

end Parity

end Englib
