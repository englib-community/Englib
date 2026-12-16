/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Range of an electric car: definitions

The definitions of `Englib.Automotive.Electric` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400205`
-/

@[expose] public section

namespace Englib

namespace Electric

/-- Energy used per distance at the speed `v`: rolling `c` and air drag `k v²`.
Over `Rat`, the model's `use` (`useQ_eq`). -/
def useQ (c k v : Rat) : Rat := c + k * v ^ 2

/-- Distance on a charge `E`. Over `Rat`, the model's `range` (`rangeQ_eq`). -/
def rangeQ (E c k v : Rat) : Rat := E / useQ c k v

end Electric

end Englib
