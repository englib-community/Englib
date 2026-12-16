/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# CO₂ from combustion: definitions

The definitions of `Englib.Environmental.Combustion` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401101`
-/

@[expose] public section

namespace Englib

namespace Combustion

/-- CO₂ mass `m c M_CO₂ / M_C`: fuel mass `m`, carbon fraction `c`, molar masses as inputs.
Over `Rat`, the model's `co2` (`co2Q_eq`). -/
def co2Q (m c Mco2 Mc : Rat) : Rat := m * c * Mco2 / Mc

end Combustion

end Englib
