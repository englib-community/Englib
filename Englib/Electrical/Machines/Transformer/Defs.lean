/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Transformers with losses and induction motors: definitions

The definitions of `Englib.Electrical.Machines.Transformer` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400806`
-/

@[expose] public section

namespace Englib

/-- Efficiency at the load `x`: power delivered `S x`, iron losses `i`, copper losses `c x²`.
Over `Rat`, the model's `efficiency` (`efficiencyQ_eq`). -/
def Transformer.efficiencyQ (S i c x : Rat) : Rat := S * x / (S * x + i + c * x ^ 2)

/-- Torque at the slip `s`, up to a constant factor: rotor resistance `R`, reactance `X`.
Over `Rat`, the model's `torque` (`torqueQ_eq`). -/
def InductionMotor.torqueQ (R X s : Rat) : Rat := s * R / (R ^ 2 + (s * X) ^ 2)

end Englib
