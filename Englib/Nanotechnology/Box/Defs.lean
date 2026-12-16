/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Electrons in a tiny box: definitions

The definitions of `Englib.Nanotechnology.Box` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401804`
-/

@[expose] public section

namespace Englib

namespace Box

/-- Energy of level `n` in a box of size `L`. Over `Rat`, the model's `level` (`levelQ_eq`). -/
def levelQ (c L : Rat) (n : Nat) : Rat := (n : Rat) ^ 2 * c / L ^ 2

end Box

end Englib
