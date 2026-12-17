/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Elementary.Factorial.Defs
public import Englib.Core.Elementary.Exp.Defs

/-!
# Enough spare parts for a period: definitions

The definitions of `Englib.Practice.Spares` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.Spares

/-- `Σ_{k ≤ s} mᵏ / k!`, as a fraction. Over `Rat`, the model's `partialSum` (`partialSumQ_eq`). -/
def partialSumQ (m : Rat) (s : Nat) : Rat :=
  (List.ofFn fun (j : Fin (s + 1)) => (fun k : Nat => m ^ k / fact k) j).sum

end Englib.Spares
