/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Rolling bearing life: definitions over the rationals

`Englib.Mechanical.Machine.Bearing` defines the life and the damage over any field, with Mathlib;
these are the same over `Rat`, computed without it, for the checker.
`Bearing.damageQ_eq` (in the model) proves them equal.

## Field

ANZSRC 2020 `401708`
-/

@[expose] public section

namespace Englib

namespace Bearing

/-- Life at the load `P`, in the unit of turns that the rating `C` is for: `(C / P) ^ p`. -/
def lifeQ (C : Rat) (p : Nat) (P : Rat) : Rat := (C / P) ^ p

/-- Share of the life used by `N i` turns at the load `P i`, summed over the loads. -/
def damageQ {n : Nat} (C : Rat) (p : Nat) (N P : Fin n → Rat) : Rat :=
  (List.ofFn fun i => N i / lifeQ C p (P i)).sum

end Bearing

end Englib
