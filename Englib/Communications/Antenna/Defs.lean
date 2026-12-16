/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Antenna size and radiated power: definitions

The definitions of `Englib.Communications.Antenna` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400601`
-/

@[expose] public section

namespace Englib

namespace Antenna

/-- Half-wave dipole length (m): shortening factor `k`, speed of light `c` (m/s), frequency `f`
(Hz). Over `Rat`, the model's `dipole` (`dipoleQ_eq`). -/
def dipoleQ (k c f : Rat) : Rat := k * c / (2 * f)

/-- Radiated power (dBm): transmitter `P` (dBm), antenna gain `G` (dBi), cable loss `L` (dB).
Over `Rat`, the model's `eirp` (`eirpQ_eq`). -/
def eirpQ (P G L : Rat) : Rat := P + G - L

/-- Start of the far field (m): antenna size `D` (m), wavelength `w` (m).
Over `Rat`, the model's `farField` (`farFieldQ_eq`). -/
def farFieldQ (D w : Rat) : Rat := 2 * D ^ 2 / w

end Antenna

end Englib
