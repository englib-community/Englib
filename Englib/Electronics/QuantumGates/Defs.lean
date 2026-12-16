/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Error budget of a quantum circuit: definitions

The definitions of `Englib.Electronics.QuantumGates` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400912`
-/

@[expose] public section

namespace Englib

namespace QuantumGates

/-- Probability that `n` gates of error `p` all succeed.
Over `Rat`, the model's `success` (`successQ_eq`). -/
def successQ (p : Rat) (n : Nat) : Rat := (1 - p) ^ n

end QuantumGates

end Englib
