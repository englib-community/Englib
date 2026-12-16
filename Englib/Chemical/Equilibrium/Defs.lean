/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Chemical equilibrium: definitions

The definitions of `Englib.Chemical.Equilibrium` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400408`
-/

@[expose] public section

namespace Englib

namespace Equilibrium

/-- Claim: the extent at equilibrium lies between `lo` and `hi`. -/
structure Bracket (n : Nat) where
  /-- Concentrations at the start. -/
  start : Fin n → Rat
  /-- Number of each reactant. -/
  reactant : Fin n → Nat
  /-- Number of each product. -/
  product : Fin n → Nat
  /-- Equilibrium constant. -/
  constant : Rat
  /-- Lowest extent. -/
  lo : Rat
  /-- Highest extent. -/
  hi : Rat

namespace Bracket

variable {c}

end Bracket

end Equilibrium

end Englib
