/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Battery packs: definitions

The definitions of `Englib.Chemical.BatteryPack` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400404`
-/

@[expose] public section

namespace Englib

namespace BatteryPack

/-- Pack voltage (V): `s` cells of voltage `v` in series.
Over `Rat`, the model's `voltage` (`voltageQ_eq`). -/
def voltageQ (s : Nat) (v : Rat) : Rat := s * v

/-- Pack capacity (Ah): `p` strings of cells of capacity `c` in parallel.
Over `Rat`, the model's `capacity` (`capacityQ_eq`). -/
def capacityQ (p : Nat) (c : Rat) : Rat := p * c

/-- Pack energy (Wh). Over `Rat`, the model's `energy` (`energyQ_eq`). -/
def energyQ (s p : Nat) (v c : Rat) : Rat := voltageQ s v * capacityQ p c

/-- Hours of use at a current `I` (A). Over `Rat`, the model's `runtime` (`runtimeQ_eq`). -/
def runtimeQ (p : Nat) (c I : Rat) : Rat := capacityQ p c / I

end BatteryPack

end Englib
