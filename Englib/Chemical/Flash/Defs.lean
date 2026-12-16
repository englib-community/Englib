/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Separating a mixture into vapour and liquid: definitions

The definitions of `Englib.Chemical.Flash` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400409`
-/

@[expose] public section

namespace Englib

namespace Flash

variable {n : Nat}

/-- A feed with exact data and a claimed bracket of the share of vapour. -/
structure Feed (n : Nat) where
  /-- Fractions. -/
  z : Fin n → Rat
  /-- Equilibrium numbers. -/
  k : Fin n → Rat
  /-- Lower end of the bracket. -/
  lo : Rat
  /-- Upper end of the bracket. -/
  hi : Rat

namespace Feed

variable (c : Feed n)

variable {c}

end Feed

end Flash

end Englib
