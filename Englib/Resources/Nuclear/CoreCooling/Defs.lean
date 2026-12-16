/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Compliance

/-!
# Acceptance criteria of emergency core cooling, by country: definitions

The definitions of `Englib.Resources.Nuclear.CoreCooling` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401906`
-/

@[expose] public section

namespace Englib

namespace Nuclear

/-- Numerical limits. -/
structure CoolingLimits where
  /-- Peak cladding temperature, °C. -/
  cladding : Rat
  /-- Local oxidation, fraction of the cladding thickness. -/
  oxidation : Rat
  /-- Hydrogen, fraction of that from all the cladding around the fuel. -/
  hydrogen : Rat

/-- Fahrenheit to Celsius, exactly. -/
def celsius (f : Rat) : Rat := (f - 32) * 5 / 9

/-- Calculated results of an accident, and facts shown by evidence. -/
structure CoolingResult where
  /-- Peak cladding temperature, °C. -/
  cladding : Rat
  /-- Largest local oxidation, fraction. -/
  oxidation : Rat
  /-- Hydrogen, fraction. -/
  hydrogen : Rat
  /-- The core remains amenable to cooling. -/
  Coolable : Prop
  /-- Core temperature stays acceptably low and decay heat is removed as long
  as needed. -/
  LongTerm : Prop

/-- A regulation with these five criteria. -/
structure CoolingRegulation where
  /-- Country. -/
  country : Country
  /-- Name and version of the transcription. -/
  name : String
  /-- Numerical limits. -/
  limits : CoolingLimits
  /-- The limits themselves are excluded ("lower than"). -/
  strict : Bool
  /-- Peak cladding temperature. -/
  claddingRef : RuleRef
  /-- Oxidation. -/
  oxidationRef : RuleRef
  /-- Hydrogen. -/
  hydrogenRef : RuleRef
  /-- Coolable geometry. -/
  coolableRef : RuleRef
  /-- Long-term cooling. -/
  longTermRef : RuleRef

/-- A paragraph of 10 CFR 50.46. -/
def cfrRef (paragraph : String) : RuleRef where
  issuer := "United States Nuclear Regulatory Commission"
  identifier := "10 CFR 50.46"
  edition := "eCFR, 30 November 2026"
  clause := paragraph
  jurisdiction := .country .unitedStates
  force := .binding

/-- A section of the French and German technical guidelines, used in France. -/
def guidelinesRef (part : String) : RuleRef where
  issuer := "Groupe permanent chargé des réacteurs (GPR) and German experts"
  identifier := "Technical guidelines, next generation of pressurized water reactors"
  edition := "adopted on 19 and 26 October 2000"
  clause := "D.2.2, " ++ part
  jurisdiction := .country .france
  force := .recommendation

/-- Regulations and guides transcribed so far. -/
def coolingRegulations : List CoolingRegulation := [
  { country := .unitedStates
    name := "10-cfr-50.46-v1"
    limits := ⟨celsius 2200, 17 / 100, 1 / 100⟩
    strict := false
    claddingRef := cfrRef "(b)(1)"
    oxidationRef := cfrRef "(b)(2)"
    hydrogenRef := cfrRef "(b)(3)"
    coolableRef := cfrRef "(b)(4)"
    longTermRef := cfrRef "(b)(5)" },
  { country := .france
    name := "technical-guidelines-2000-surge-line-v1"
    limits := ⟨1200, 17 / 100, 1 / 100⟩
    strict := true
    claddingRef := guidelinesRef "peak cladding temperature"
    oxidationRef := guidelinesRef "cladding oxidation"
    hydrogenRef := guidelinesRef "hydrogen"
    coolableRef := guidelinesRef "no long deteriorated cooling"
    longTermRef := guidelinesRef "long-term coolability, criterion justified by the designer" }]

/-- A result against a limit. -/
def CoolingRegulation.Within (R : CoolingRegulation) (x limit : Rat) : Prop :=
  x ≤ limit ∧ (R.strict = true → x ≠ limit)

instance CoolingRegulation.decidableWithin (R : CoolingRegulation) (x limit : Rat) :
    Decidable (R.Within x limit) := by
  unfold CoolingRegulation.Within; infer_instance

/-- The regulation of a country with this name. -/
def CoolingRegulation.find? (country name : String) : Option CoolingRegulation :=
  coolingRegulations.find? fun R => R.country.code == country && R.name == name

/-- A regulation as a rule. -/
def CoolingRegulation.rule (R : CoolingRegulation) : Rule CoolingResult where
  requirements := [
    ⟨R.claddingRef, fun _ => True, fun c => R.Within c.cladding R.limits.cladding⟩,
    ⟨R.oxidationRef, fun _ => True, fun c => R.Within c.oxidation R.limits.oxidation⟩,
    ⟨R.hydrogenRef, fun _ => True, fun c => R.Within c.hydrogen R.limits.hydrogen⟩,
    ⟨R.coolableRef, fun _ => True, fun c => c.Coolable⟩,
    ⟨R.longTermRef, fun _ => True, fun c => c.LongTerm⟩]

/-- What is left to evidence. -/
def CoolingRegulation.evidence (R : CoolingRegulation) : List RuleRef :=
  [R.coolableRef, R.longTermRef]

/-- **Exact check** of the three numerical criteria. -/
def CoolingResult.Check (c : CoolingResult) (R : CoolingRegulation) : Prop :=
  R.Within c.cladding R.limits.cladding ∧ R.Within c.oxidation R.limits.oxidation ∧
    R.Within c.hydrogen R.limits.hydrogen

instance CoolingResult.decidableCheck (c : CoolingResult) (R : CoolingRegulation) :
    Decidable (c.Check R) := by
  unfold CoolingResult.Check; infer_instance

end Nuclear

end Englib
