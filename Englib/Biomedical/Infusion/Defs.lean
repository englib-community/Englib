/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Setting an infusion pump: definitions

The definitions of `Englib.Biomedical.Infusion` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400308`
-/

@[expose] public section

namespace Englib

namespace Infusion

/-- Pump rate (mL/h): dose rate `D` (mg/kg/h), weight `W` (kg), concentration `C` (mg/mL).
Over `Rat`, the model's `rate` (`rateQ_eq`). -/
def rateQ (D W C : Rat) : Rat := D * W / C

/-- Dose (mg/kg) after `t` hours at a rate `r`. Over `Rat`, the model's `dose` (`doseQ_eq`). -/
def doseQ (r C W t : Rat) : Rat := r * C * t / W

/-- Drops per minute for `n` drops per mL. Over `Rat`, the model's `drops` (`dropsQ_eq`). -/
def dropsQ (r n : Rat) : Rat := r * n / 60

end Infusion

end Englib
