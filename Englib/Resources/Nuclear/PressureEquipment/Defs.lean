/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Compliance

/-!
# Nuclear pressure equipment: rules by country: definitions

The definitions of `Englib.Resources.Nuclear.PressureEquipment` (see there for what they mean),
without its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401906`
-/

@[expose] public section

namespace Englib

namespace Nuclear

/-- Measured properties of a ferritic steel, weld included. -/
structure FerriticSteel where
  /-- Elongation at break, room temperature, fraction. -/
  elongation : Rat
  /-- Impact energy at 0 °C, ISO V specimen, J. -/
  impact : Rat
  /-- Tensile strength, room temperature, MPa. -/
  strength : Rat

/-- A rule on ferritic steel. -/
structure MaterialRegulation where
  /-- Country. -/
  country : Country
  /-- Name and version of the transcription. -/
  name : String
  /-- Least elongation. -/
  elongation : Rat
  /-- Least impact energy, J. -/
  impact : Rat
  /-- Strength from which more impact energy is asked, MPa. -/
  highStrength : Rat
  /-- Least impact energy from that strength, J. -/
  impactHigh : Rat
  /-- Largest strength, MPa. -/
  strength : Rat
  /-- Where it is written. -/
  ref : RuleRef

/-- An article of the French order on nuclear pressure equipment. -/
def espnRef (article : String) : RuleRef where
  issuer := "Minister in charge of nuclear safety"
  identifier := "Arrêté du 30 décembre 2015, équipements sous pression nucléaires"
  edition := "amended by the order of 3 September 2018"
  clause := article
  jurisdiction := .country .france
  force := .binding

/-- Rules on steel transcribed so far. -/
def materialRegulations : List MaterialRegulation := [
  { country := .france
    name := "arrete-2015-12-30-n1-ferritic-v1"
    elongation := 20 / 100
    impact := 40
    highStrength := 600
    impactHigh := 60
    strength := 800
    ref := espnRef "annex I, 4.2" }]

/-- The rule of a country with this name. -/
def MaterialRegulation.find? (country name : String) : Option MaterialRegulation :=
  materialRegulations.find? fun R => R.country.code == country && R.name == name

/-- Impact energy asked of a steel. -/
def MaterialRegulation.impactFor (R : MaterialRegulation) (s : FerriticSteel) : Rat :=
  if R.highStrength ≤ s.strength then R.impactHigh else R.impact

/-- The requirement. -/
def MaterialRegulation.Holds (R : MaterialRegulation) (s : FerriticSteel) : Prop :=
  R.elongation ≤ s.elongation ∧ R.impactFor s ≤ s.impact ∧ s.strength ≤ R.strength

instance MaterialRegulation.decidableHolds (R : MaterialRegulation) (s : FerriticSteel) :
    Decidable (R.Holds s) := by
  unfold MaterialRegulation.Holds; infer_instance

/-- As a rule. -/
def MaterialRegulation.rule (R : MaterialRegulation) : Rule FerriticSteel where
  requirements := [⟨R.ref, fun _ => True, R.Holds⟩]

/-- A value for each category of situation: normal (2), rare (3), very unlikely (4). -/
structure FlawFactors where
  /-- Start of tearing, category 2. -/
  tearing2 : Rat
  /-- Start of tearing, category 3. -/
  tearing3 : Rat
  /-- Instability, category 2. -/
  unstable2 : Rat
  /-- Instability, category 3. -/
  unstable3 : Rat
  /-- Instability, category 4. -/
  unstable4 : Rat

/-- Every factor of `f` is at least that of `g`. -/
def FlawFactors.Covers (f g : FlawFactors) : Prop :=
  g.tearing2 ≤ f.tearing2 ∧ g.tearing3 ≤ f.tearing3 ∧ g.unstable2 ≤ f.unstable2 ∧
    g.unstable3 ≤ f.unstable3 ∧ g.unstable4 ≤ f.unstable4

instance FlawFactors.decidableCovers (f g : FlawFactors) : Decidable (f.Covers g) := by
  unfold FlawFactors.Covers; infer_instance

/-- A main circuit in service. Pressures in the same unit, above atmosphere. -/
structure CircuitInService where
  /-- Design pressure. -/
  design : Rat
  /-- Largest allowed pressure (PS). -/
  allowed : Rat
  /-- Highest pressure in category 2 situations. -/
  reached2 : Rat
  /-- Highest pressure in category 3 situations. -/
  reached3 : Rat
  /-- The same with the unavailable valves that the rule assumes. -/
  reached3Degraded : Rat
  /-- Pressure of the last test. -/
  test : Rat
  /-- Years between complete requalifications. -/
  years : Rat
  /-- Largest load factors with the flaws left in service. -/
  flaws : FlawFactors
  /-- Inspections, crack removal, test without damage, and the rest of the articles. -/
  Remaining : Prop

/-- A rule on main circuits in service. -/
structure CircuitRegulation where
  /-- Country. -/
  country : Country
  /-- Name and version of the transcription. -/
  name : String
  /-- Largest pressure in category 2, share of PS. -/
  share2 : Rat
  /-- Largest pressure in category 3, share of PS. -/
  share3 : Rat
  /-- The same with unavailable valves. -/
  share3Degraded : Rat
  /-- Least test pressure, share of the design pressure. -/
  testShare : Rat
  /-- Largest interval, years. -/
  years : Rat
  /-- Least factors. -/
  flaws : FlawFactors
  /-- Pressure reached. -/
  pressureRef : RuleRef
  /-- Flaws. -/
  flawRef : RuleRef
  /-- Interval. -/
  intervalRef : RuleRef
  /-- Test. -/
  testRef : RuleRef
  /-- What is left to evidence. -/
  remainingRef : RuleRef

/-- An article of the French order on main circuits in service. -/
def circuitRef (article : String) : RuleRef where
  issuer := "Ministers in charge of industry and environment"
  identifier := "Arrêté du 10 novembre 1999, circuits primaire et secondaires principaux"
  edition := "amended by the order of 3 September 2018"
  clause := article
  jurisdiction := .country .france
  force := .binding

/-- Rules on main circuits transcribed so far. -/
def circuitRegulations : List CircuitRegulation := [
  { country := .france
    name := "arrete-1999-11-10-v1"
    share2 := 1
    share3 := 110 / 100
    share3Degraded := 120 / 100
    testShare := 12 / 10
    years := 10
    flaws := ⟨13 / 10, 11 / 10, 2, 16 / 10, 12 / 10⟩
    pressureRef := circuitRef "4-II-c"
    flawRef := circuitRef "13-II"
    intervalRef := circuitRef "15-I"
    testRef := circuitRef "15-III, test pressure"
    remainingRef := circuitRef "4, 13 and 15, other requirements" }]

/-- The rule of a country with this name. -/
def CircuitRegulation.find? (country name : String) : Option CircuitRegulation :=
  circuitRegulations.find? fun R => R.country.code == country && R.name == name

/-- Limits on the pressure reached. -/
def CircuitRegulation.PressureOK (R : CircuitRegulation) (c : CircuitInService) : Prop :=
  c.reached2 ≤ R.share2 * c.allowed ∧ c.reached3 ≤ R.share3 * c.allowed ∧
    c.reached3Degraded ≤ R.share3Degraded * c.allowed

instance CircuitRegulation.decidablePressureOK (R : CircuitRegulation) (c : CircuitInService) :
    Decidable (R.PressureOK c) := by
  unfold CircuitRegulation.PressureOK; infer_instance

/-- All that can be computed. -/
def CircuitRegulation.Check (R : CircuitRegulation) (c : CircuitInService) : Prop :=
  R.PressureOK c ∧ c.flaws.Covers R.flaws ∧ c.years ≤ R.years ∧ R.testShare * c.design ≤ c.test

instance CircuitRegulation.decidableCheck (R : CircuitRegulation) (c : CircuitInService) :
    Decidable (R.Check c) := by
  unfold CircuitRegulation.Check; infer_instance

/-- As a rule. -/
def CircuitRegulation.rule (R : CircuitRegulation) : Rule CircuitInService where
  requirements := [
    ⟨R.pressureRef, fun _ => True, R.PressureOK⟩,
    ⟨R.flawRef, fun _ => True, fun c => c.flaws.Covers R.flaws⟩,
    ⟨R.intervalRef, fun _ => True, fun c => c.years ≤ R.years⟩,
    ⟨R.testRef, fun _ => True, fun c => R.testShare * c.design ≤ c.test⟩,
    ⟨R.remainingRef, fun _ => True, fun c => c.Remaining⟩]

end Nuclear

end Englib
