/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Runoff coefficient: definitions

The definitions of `Englib.Environmental.Runoff` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401102`
-/

@[expose] public section

namespace Englib

namespace Runoff

/-- Area-weighted runoff coefficient `∑ Cⱼ Aⱼ / ∑ Aⱼ`.
Over `Rat`, the model's `composite` (`compositeQ_eq`). -/
def compositeQ {n : Nat} (C A : Fin n → Rat) : Rat :=
  ((List.ofFn fun j => C j * A j).sum) / (List.ofFn fun j => A j).sum

end Runoff

end Englib
