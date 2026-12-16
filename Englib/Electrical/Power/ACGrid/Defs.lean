/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Grids in alternating current: definitions

The definitions of `Englib.Electrical.Power.ACGrid` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400805`
-/

@[expose] public section

namespace Englib

namespace ACGrid

/-- Voltages of the buses: real and imaginary parts. -/
structure State (n : Nat) (K : Type) where
  /-- Real part. -/
  re : Fin n → K
  /-- Imaginary part. -/
  im : Fin n → K

namespace Case

variable {c}

end Case

end ACGrid

end Englib
