/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Bank capital ratio: definitions

The definitions of `Englib.Finance.CapitalRatio` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `350204`
-/

@[expose] public section

namespace Englib

namespace CapitalRatio

/-- Risk-weighted assets. Over `Rat`, the model's `rwa` (`rwaQ_eq`). -/
def rwaQ {n : Nat} (w a : Fin n → Rat) : Rat := (List.ofFn fun i => w i * a i).sum

/-- Capital ratio. Over `Rat`, the model's `ratio` (`ratioQ_eq`). -/
def ratioQ {n : Nat} (C : Rat) (w a : Fin n → Rat) : Rat := C / rwaQ w a

end CapitalRatio

end Englib
