/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Piezoelectric sensors and actuators: definitions

The definitions of `Englib.Materials.Piezo` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401605`
-/

@[expose] public section

namespace Englib

namespace Piezo

/-- Charge (C): coefficient `d` (C/N), force `F` (N).
Over `Rat`, the model's `charge` (`chargeQ_eq`). -/
def chargeQ (d F : Rat) : Rat := d * F

/-- Open-circuit voltage (V) on a capacitance `C` (F).
Over `Rat`, the model's `voltage` (`voltageQ_eq`). -/
def voltageQ (d F C : Rat) : Rat := chargeQ d F / C

/-- Stroke (m) of a stack of `n` layers at a voltage `V`.
Over `Rat`, the model's `stroke` (`strokeQ_eq`). -/
def strokeQ (n : Nat) (d V : Rat) : Rat := n * (d * V)

end Piezo

end Englib
