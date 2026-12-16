/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Nerve stimulation pulses (Lapicque): definitions

The definitions of `Englib.Biomedical.StrengthDuration` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400309`
-/

@[expose] public section

namespace Englib

namespace StrengthDuration

/-- Threshold current (A): rheobase `Irh` (A), chronaxie `c` (s), pulse duration `t` (s).
Over `Rat`, the model's `current` (`currentQ_eq`). -/
def currentQ (Irh c t : Rat) : Rat := Irh * (1 + c / t)

/-- Charge of the threshold pulse (C). Over `Rat`, the model's `charge` (`chargeQ_eq`). -/
def chargeQ (Irh c t : Rat) : Rat := currentQ Irh c t * t

end StrengthDuration

end Englib
