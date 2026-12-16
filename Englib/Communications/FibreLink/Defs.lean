/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Power budget of a fibre link: definitions

The definitions of `Englib.Communications.FibreLink` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400605`
-/

@[expose] public section

namespace Englib

namespace FibreLink

/-- Received power (dBm): launched `P`, attenuation `α` (dB/km), length `L` (km), total splice and
connector loss `S` (dB). Over `Rat`, the model's `received` (`receivedQ_eq`). -/
def receivedQ (P α L S : Rat) : Rat := P - α * L - S

/-- Longest link (km) for a sensitivity `s` and a margin `m` (dB).
Over `Rat`, the model's `maxLength` (`maxLengthQ_eq`). -/
def maxLengthQ (P α S s m : Rat) : Rat := (P - S - s - m) / α

end FibreLink

end Englib
