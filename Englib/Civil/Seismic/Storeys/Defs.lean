/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Buildings shaken sideways: definitions

The definitions of `Englib.Civil.Seismic.Storeys` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400506`
-/

@[expose] public section

namespace Englib

namespace Seismic

/-- Building pushed sideways. -/
structure Building where
  /-- Number of floors. -/
  floors : Nat
  /-- Side force on each floor. -/
  force : Nat → Rat
  /-- Side stiffness of each storey. -/
  stiffness : Nat → Rat
  /-- Side strength of each storey. -/
  strength : Nat → Rat
  /-- Largest allowed drift of each storey. -/
  drift : Nat → Rat

namespace Building

variable (b : Building)

variable {b}

end Building

end Seismic

end Englib
