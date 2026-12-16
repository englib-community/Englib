/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Implants that take load from the bone: definitions

The definitions of `Englib.Biomedical.StressShielding` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400302`
-/

@[expose] public section

namespace Englib

namespace StressShielding

/-- Share of the load taken by the implant: moduli `Ei`, `Eb` (Pa), areas `Ai`, `Ab` (m²).
Over `Rat`, the model's `implantShare` (`implantShareQ_eq`). -/
def implantShareQ (Ei Ai Eb Ab : Rat) : Rat := Ei * Ai / (Ei * Ai + Eb * Ab)

end StressShielding

end Englib
