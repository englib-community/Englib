/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Chemical.FlameTemperature.Defs
public import Englib.Chemical.Combustion
public import Englib.Core.Gas.Mixture

/-!
# Adiabatic flame temperature

A fuel burnt completely in air, with no heat lost, heats its products until their enthalpy equals
that of the fuel and air that came in: this is the adiabatic flame temperature, the hottest the
flame can be. The enthalpies of the NASA Glenn coefficients (`Englib.Core.Gas.Nasa`) include the
enthalpy of formation, so the heat of the reaction needs no separate value.

## Main definitions

* `Flame.Fuel`: a fuel of the gas catalog with its atoms `CₓHᵧO_z`; `Flame.fuels`.
* `Flame.reactants`, `Flame.products`: moles per mole of fuel (`Combustion.flue`).
* `Flame.Bracket`: the products at `Tlo` hold less enthalpy than the reactants, at `Thi` more.

## Main statements

* `Flame.Bracket.below`, `Flame.Bracket.above`: **the energy balance brackets the flame
  temperature**: `H_products(Tlo) ≤ H_reactants(Tin) ≤ H_products(Thi)`.

## Implementation notes

Complete combustion (`Combustion.flue`: no CO, no dissociation, which lowers real flame
temperatures above about 2000 K), no heat lost, ideal gases, constant pressure. Air is O₂ and
N₂ only, with `r` moles of N₂ per mole of O₂ (a parameter). The enthalpy of each gas grows with
its temperature over its ranges, so the bracket holds the flame temperature; the theorems state
the energy balance itself.

## Tags

adiabatic flame temperature, combustion, energy balance, NASA polynomials

## Summary

- Contents: adiabatic flame temperature of methane, hydrogen or carbon monoxide in air
- Results: **exact bracket of the flame temperature by the energy balance**

## Field

ANZSRC 2020 `400402`
-/

@[expose] public section

namespace Englib

namespace Flame

open Gas

/-- The reactants per mole of fuel: the fuel, and `n` times the oxygen it needs with `r` moles
of nitrogen per mole of oxygen. -/
def reactants (f : Fuel) (n r : ℚ) : List (Species × ℚ) :=
  [(f.gas, 1), (oxygen, n * Combustion.oxygen f.x f.y f.z),
    (nitrogen, n * r * Combustion.oxygen f.x f.y f.z)]

/-- The checker's `reactantsQ` (over `ℚ`, in `Defs`) is `reactants`. -/
theorem reactantsQ_eq (f : Fuel) (n r : ℚ) :
    reactantsQ f n r = reactants f n r :=
  by simp only [reactantsQ, reactants, Englib.Combustion.oxygenQ_eq]

/-- The products per mole of fuel (`Combustion.flue`). -/
def products (f : Fuel) (n r : ℚ) : List (Species × ℚ) :=
  let g := Combustion.flue f.x f.y f.z n r
  [(carbonDioxide, g.co2), (water, g.h2o), (oxygen, g.o2), (nitrogen, g.n2)]

/-- The checker's `productsQ` (over `ℚ`, in `Defs`) is `products`. -/
theorem productsQ_eq (f : Fuel) (n r : ℚ) :
    productsQ f n r = products f n r :=
  by simp only [productsQ, products, Englib.Combustion.flueQ_eq]

/-- The energy balance brackets the flame temperature: no negative amount, the logarithm bounds
apply, and, with exact bounds, the products at `Tlo` hold less enthalpy than the reactants at
`Tin`, and at `Thi` more; every temperature lies in the ranges of the coefficients. -/
def Bracket (f : Fuel) (n r Tin Tlo Thi : ℚ) : Prop :=
  (∀ p ∈ reactants f n r, 0 ≤ p.2) ∧ (∀ p ∈ products f n r, 0 ≤ p.2) ∧
    Nasa7.LogOk Tin ∧ Nasa7.LogOk Tlo ∧ Nasa7.LogOk Thi ∧
    hmixHi (products f n r) Tlo ≤ hmixLo (reactants f n r) Tin ∧
    hmixHi (reactants f n r) Tin ≤ hmixLo (products f n r) Thi ∧
    (∀ p ∈ reactants f n r, p.1.Covers Tin) ∧
    (∀ p ∈ products f n r, p.1.Covers Tlo ∧ p.1.Covers Thi)

instance (f : Fuel) (n r Tin Tlo Thi : ℚ) : Decidable (Bracket f n r Tin Tlo Thi) := by
  unfold Bracket Nasa7.LogOk LogBounds.Ok Species.Covers; infer_instance

/-- The checker's `BracketQ` (over `ℚ`, in `Defs`, written by hand) is `Bracket`. -/
theorem BracketQ_eq (f : Fuel) (n r Tin Tlo Thi : ℚ) :
    BracketQ f n r Tin Tlo Thi = Bracket f n r Tin Tlo Thi := by
  simp only [BracketQ, Bracket, reactantsQ_eq, productsQ_eq, Nasa7.LogOkQ_eq, hmixLoQ_eq,
    hmixHiQ_eq]

namespace Bracket

variable {f : Fuel} {n r Tin Tlo Thi : ℚ}

/-- **The products at `Tlo` hold at most the enthalpy of the reactants**: the flame is at least
as hot as `Tlo`. -/
theorem below (h : Bracket f n r Tin Tlo Thi) :
    hmix (products f n r) Tlo ≤ hmix (reactants f n r) Tin := by
  obtain ⟨hr, hp, hin, hlo, -, h1, -⟩ := h
  have a := (hmix_mem hp hlo).2
  have b := (hmix_mem hr hin).1
  have c : ((hmixHi (products f n r) Tlo : ℚ) : ℝ) ≤ (hmixLo (reactants f n r) Tin : ℚ) := by
    exact_mod_cast h1
  linarith

/-- **The products at `Thi` hold at least the enthalpy of the reactants**: the flame is at most
as hot as `Thi`. -/
theorem above (h : Bracket f n r Tin Tlo Thi) :
    hmix (reactants f n r) Tin ≤ hmix (products f n r) Thi := by
  obtain ⟨hr, hp, hin, -, hhi, -, h2, -⟩ := h
  have a := (hmix_mem hr hin).2
  have b := (hmix_mem hp hhi).1
  have c : ((hmixHi (reactants f n r) Tin : ℚ) : ℝ) ≤ (hmixLo (products f n r) Thi : ℚ) := by
    exact_mod_cast h2
  linarith

end Bracket

end Flame

end Englib
