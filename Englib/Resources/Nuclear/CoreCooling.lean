/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Resources.Nuclear.CoreCooling.Defs
public import Englib.Core.Compliance
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.NormNum

/-!
# Acceptance criteria of emergency core cooling, by country

The criteria for a loss of coolant accident. The country is data
(`CoolingRegulation`); the first one transcribed are the United States (a regulation) and
France (a guide).

## Main definitions

* `Nuclear.CoolingLimits`, `Nuclear.CoolingResult`.
* `Nuclear.CoolingRegulation`, `Nuclear.coolingRegulations`.
* `Nuclear.CoolingRegulation.rule`: a regulation as a `Rule`.

## Main statements

* `Nuclear.CoolingResult.compliesGiven`: exact checks of calculated results
  leave only the criteria that need evidence.

## Implementation notes

United States: 10 CFR 50.46(b), read on ecfr.gov as of 30 November 2026, in
our own words. Temperatures are in °C: `2200 °F` is exactly `10840/9 °C`. The
evaluation model and its uncertainty (50.46(a)), reporting duties, scope of
fuel types and the definitions of oxidation are not covered; `CoolingResult`
holds the results of a model the regulator accepts, which is evidence. Not
reviewed by a nuclear safety expert. Other countries need other data, or
other fields if their law has another structure.

France: technical guidelines of 2000, section D.2.2, read in English, in our own words. It is
a **recommendation** for new pressurized water reactors, and these numbers are written
**for one accident**, the surge line break in reactor state A. Its limits are strict.
Its other criteria (reactivity accidents, boiling crisis, overpressure) are not covered.

## Tags

nuclear engineering, emergency core cooling, LOCA, cladding, regulation

## Summary

- Contents: emergency core cooling criteria, country as data; United States: 10 CFR 50.46(b)
- Results: exact checks leave only the criteria that need evidence

## Field

ANZSRC 2020 `401906`
-/

@[expose] public section

namespace Englib

namespace Nuclear

/-- **The check leaves only `R.evidence`.** -/
theorem CoolingResult.compliesGiven {c : CoolingResult} {R : CoolingRegulation}
    (h : c.Check R) : R.rule.CompliesGiven R.evidence c := by
  intro r hr he _
  simp only [CoolingRegulation.rule, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2
  · simp [CoolingRegulation.evidence] at he
  · simp [CoolingRegulation.evidence] at he

end Nuclear

end Englib
