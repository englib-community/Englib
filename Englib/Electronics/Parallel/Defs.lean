/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Speed-up on many processors (Amdahl's law): definitions

The definitions of `Englib.Electronics.Parallel` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400903`
-/

@[expose] public section

namespace Englib

namespace Parallel

/-- Speed-up with `n` processors when a share `p` of the work runs in parallel.
Over `Rat`, the model's `speedup` (`speedupQ_eq`). -/
def speedupQ (p n : Rat) : Rat := 1 / ((1 - p) + p / n)

end Parallel

end Englib
