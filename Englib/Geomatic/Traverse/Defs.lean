/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Closing a traverse: definitions

The definitions of `Englib.Geomatic.Traverse` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401306`
-/

@[expose] public section

namespace Englib

namespace Traverse

/-- Legs after the Bowditch correction: `dᵢ − (∑ d) lᵢ / ∑ l`.
Over `Rat`, the model's `corrected` (`correctedQ_eq`). -/
def correctedQ {n : Nat} (d l : Fin n → Rat) : Fin n → Rat :=
  fun i => d i - ((List.ofFn fun j => d j).sum) * l i / (List.ofFn fun j => l j).sum

end Traverse

end Englib
