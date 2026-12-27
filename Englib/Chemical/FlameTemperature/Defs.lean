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
@[macro_inline] def fuels : List Fuel :=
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

/-- The energy balance brackets the flame temperature: no negative amount, the logarithm bounds
apply, and, with exact bounds, the products at `Tlo` hold less enthalpy than the reactants at
`Tin`, and at `Thi` more; every temperature lies in the ranges of the coefficients. Over `Rat`,
the model's `Bracket` (`BracketQ_eq`); written by hand. -/
def BracketQ (f : Fuel) (n r Tin Tlo Thi : Rat) : Prop :=
  (∀ p ∈ reactantsQ f n r, 0 ≤ p.2) ∧ (∀ p ∈ productsQ f n r, 0 ≤ p.2) ∧
    Nasa7.LogOkQ Tin ∧ Nasa7.LogOkQ Tlo ∧ Nasa7.LogOkQ Thi ∧
    hmixHiQ (productsQ f n r) Tlo ≤ hmixLoQ (reactantsQ f n r) Tin ∧
    hmixHiQ (reactantsQ f n r) Tin ≤ hmixLoQ (productsQ f n r) Thi ∧
    (∀ p ∈ reactantsQ f n r, p.1.Covers Tin) ∧
    (∀ p ∈ productsQ f n r, p.1.Covers Tlo ∧ p.1.Covers Thi)

instance (f : Fuel) (n r Tin Tlo Thi : Rat) : Decidable (BracketQ f n r Tin Tlo Thi) := by
  unfold BracketQ Nasa7.LogOkQ LogBounds.OkQ Species.Covers; infer_instance

end Flame

end Englib
