/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Coulomb blockade: definitions

The definitions of `Englib.Nanotechnology.CoulombBlockade` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401804`
-/

@[expose] public section

namespace Englib

namespace CoulombBlockade

/-- Charging energy (J): charge `e` (C), capacitance `C` (F).
Over `Rat`, the model's `charging` (`chargingQ_eq`). -/
def chargingQ (e C : Rat) : Rat := e ^ 2 / (2 * C)

end CoulombBlockade

end Englib
