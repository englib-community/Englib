/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Chemical.Combustion.Defs
public import Englib.Core.Gas.Mixture.Defs

/-!
# Adiabatic flame temperature: definitions

The definitions of `Englib.Chemical.FlameTemperature` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400402`
-/

@[expose] public section

namespace Englib

namespace Flame

open Gas

/-- A fuel of the gas catalog and its atoms `CₓHᵧO_z`. -/
structure Fuel where
  /-- The gas. -/
  gas : Species
  /-- Carbon atoms. -/
  x : Rat
  /-- Hydrogen atoms. -/
  y : Rat
  /-- Oxygen atoms. -/
  z : Rat

/-- The fuels of the catalog: methane CH₄, hydrogen H₂, carbon monoxide CO. -/
def fuels : List Fuel :=
  [⟨methane, 1, 4, 0⟩, ⟨hydrogen, 0, 2, 0⟩, ⟨carbonMonoxide, 1, 0, 1⟩]

end Flame

end Englib

namespace Englib

namespace Flame

open Gas

/-- The reactants per mole of fuel: the fuel, and `n` times the oxygen it needs with `r` moles
of nitrogen per mole of oxygen. Over `Rat`, the model's `reactants` (`reactantsQ_eq`). -/
def reactantsQ (f : Fuel) (n r : Rat) : List (Species × Rat) :=
  [(f.gas, 1), (oxygen, n * Combustion.oxygenQ f.x f.y f.z),
    (nitrogen, n * r * Combustion.oxygenQ f.x f.y f.z)]

/-- The products per mole of fuel (`Combustion.flue`).
Over `Rat`, the model's `products` (`productsQ_eq`). -/
def productsQ (f : Fuel) (n r : Rat) : List (Species × Rat) :=
  let g := Combustion.flueQ f.x f.y f.z n r
  [(carbonDioxide, g.co2), (water, g.h2o), (oxygen, g.o2), (nitrogen, g.n2)]

end Flame

end Englib
