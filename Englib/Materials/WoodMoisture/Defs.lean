/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Wood that shrinks as it dries: definitions

The definitions of `Englib.Materials.WoodMoisture` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401610`
-/

@[expose] public section

namespace Englib

namespace WoodMoisture

/-- Moisture content: wet and dry masses. Over `Rat`, the model's `moisture` (`moistureQ_eq`). -/
def moistureQ (wet dry : Rat) : Rat := (wet - dry) / dry

/-- Shrinkage of a size `D` from moisture `m` to `m'`: total shrinkage `s`, fibre saturation `f`.
Over `Rat`, the model's `shrink` (`shrinkQ_eq`). -/
def shrinkQ (D s f m m' : Rat) : Rat := D * s * (min m f - min m' f) / f

end WoodMoisture

end Englib
