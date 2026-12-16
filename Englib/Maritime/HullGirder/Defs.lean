/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Bending of a ship hull: definitions

The definitions of `Englib.Maritime.HullGirder` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401504`
-/

@[expose] public section

namespace Englib

namespace HullGirder

/-- Stress (Pa): moments `Msw`, `Mw` (N m), section modulus `Z` (m³).
Over `Rat`, the model's `stress` (`stressQ_eq`). -/
def stressQ (Msw Mw Z : Rat) : Rat := (Msw + Mw).abs / Z

end HullGirder

end Englib
