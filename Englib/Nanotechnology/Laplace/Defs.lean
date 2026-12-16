/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Laplace pressure in nanodroplets: definitions

The definitions of `Englib.Nanotechnology.Laplace` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401807`
-/

@[expose] public section

namespace Englib

namespace Laplace

/-- Pressure jump (Pa): surface tension `γ` (N/m), radius `r` (m).
Over `Rat`, the model's `pressure` (`pressureQ_eq`). -/
def pressureQ (γ r : Rat) : Rat := 2 * γ / r

end Laplace

end Englib
