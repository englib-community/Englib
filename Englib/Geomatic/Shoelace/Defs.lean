/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Area of a parcel from its corners (shoelace formula): definitions

The definitions of `Englib.Geomatic.Shoelace` that the checker runs (see there for what they mean),
without its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401302`
-/

@[expose] public section

namespace Englib

namespace Shoelace

/-- The next corner, `i + 1` (the last one goes back to the first): Mathlib's `finRotate n i`,
as core Lean computes it (`nextQ_eq`); written by hand. -/
def nextQ {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- Twice the signed area of the polygon of corners `(x i, y i)`. Over `Rat`, the model's
`twiceArea` (`twiceAreaQ_eq`); written by hand. -/
def twiceAreaQ {n : Nat} (x y : Fin n → Rat) : Rat :=
  (List.ofFn fun i => x i * y (nextQ i) - x (nextQ i) * y i).sum

end Shoelace

end Englib
