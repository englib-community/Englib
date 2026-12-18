/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Treatment trains: removal in series: definitions

The definitions of `Englib.Chemical.WaterTreatment` that the checker runs (see there for what they
mean), without its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400411`
-/

@[expose] public section

namespace Englib

namespace Treatment

/-- Share that passes `n` stages, `Π (1 − ηᵢ)`. Over `Rat`, the model's `passing`
(`passingQ_eq`); written by hand. -/
def passingQ {n : Nat} (η : Fin n → Rat) : Rat := (List.ofFn fun i => 1 - η i).prod

/-- Share removed by `n` stages, `1 − Π (1 − ηᵢ)`. Over `Rat`, the model's `removal`
(`removalQ_eq`); written by hand. -/
def removalQ {n : Nat} (η : Fin n → Rat) : Rat := 1 - passingQ η

end Treatment

end Englib
