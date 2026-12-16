/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# DC power flow: definitions

The definitions of `Englib.Electrical.Power.DCPowerFlow` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400805`
-/

@[expose] public section

namespace Englib

namespace DCGrid

namespace State

end State

namespace State

end State

/-- A generator: bus, output, participation factor for redispatch, capacity. -/
structure Generator (n : Nat) (K : Type) where
  /-- Bus of the generator. -/
  bus : Fin n
  /-- Output in the base case (p.u.). -/
  output : K
  /-- Participation factor `α ≥ 0` in redispatch. -/
  participation : K
  /-- Maximum output (p.u.). -/
  capacity : K

namespace State

end State

variable {gens}

end DCGrid

end Englib
