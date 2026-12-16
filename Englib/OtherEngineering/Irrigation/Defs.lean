/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Irrigation water: definitions

The definitions of `Englib.OtherEngineering.Irrigation` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `409901`
-/

@[expose] public section

namespace Englib

namespace Irrigation

/-- Net irrigation need (mm): crop coefficient `Kc`, reference evapotranspiration `ET₀` (mm),
effective rain `Pe` (mm). Over `Rat`, the model's `net` (`netQ_eq`). -/
def netQ (Kc ET₀ Pe : Rat) : Rat := max 0 (Kc * ET₀ - Pe)

/-- Gross irrigation (mm) for an efficiency `e`. Over `Rat`, the model's `gross` (`grossQ_eq`). -/
def grossQ (Kc ET₀ Pe e : Rat) : Rat := netQ Kc ET₀ Pe / e

end Irrigation

end Englib
