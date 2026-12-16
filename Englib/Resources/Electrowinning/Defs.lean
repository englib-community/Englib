/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Electrowinning (Faraday's law): definitions

The definitions of `Englib.Resources.Electrowinning` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401901`
-/

@[expose] public section

namespace Englib

namespace Electrowinning

/-- Faraday constant (C/mol): Avogadro constant `6.02214076 × 10²³` times the elementary charge
`1.602176634 × 10⁻¹⁹` C, both exact in the SI since 2019. -/
def faraday : Rat := 602214076 * 1602176634 / 10 ^ 13

/-- Mass plated (g): efficiency `e`, current `I` (A), time `t` (s), molar mass `M` (g/mol), charge
`z`, Faraday constant `F`. Over `Rat`, the model's `mass` (`massQ_eq`). -/
def massQ (e I t M z F : Rat) : Rat := e * I * t * M / (z * F)

/-- Time (s) to plate a mass `m`. Over `Rat`, the model's `time` (`timeQ_eq`). -/
def timeQ (e I M z F m : Rat) : Rat := m * z * F / (e * I * M)

/-- Electrical energy per mass (J/g) at a cell voltage `U` (V).
Over `Rat`, the model's `energyPerMass` (`energyPerMassQ_eq`). -/
def energyPerMassQ (U e I t M z F : Rat) : Rat := U * I * t / massQ e I t M z F

end Electrowinning

end Englib
