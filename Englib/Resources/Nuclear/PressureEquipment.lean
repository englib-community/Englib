/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Resources.Nuclear.PressureEquipment.Defs
public import Englib.Core.Compliance
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Ring.Rat

/-!
# Nuclear pressure equipment: rules by country

## Main definitions

* `Nuclear.FerriticSteel`, `Nuclear.MaterialRegulation`: steel of the most important parts.
* `Nuclear.CircuitInService`, `Nuclear.CircuitRegulation`: main circuits in service.
* `materialRegulations`, `circuitRegulations`: the texts transcribed so far.

## Main statements

* `Nuclear.FerriticSteel.complies`: the check proves compliance with the material rule.
* `Nuclear.CircuitInService.compliesGiven`: the checks leave only the evidence.

## Implementation notes

France, from the consolidated texts published by INERIS (AIDA), in our own words, **not
reviewed by an expert**; whether a later amendment exists must be checked on Légifrance:

* order of 30 December 2015, annex I, 4.2, first case: level N1, categories I to IV,
  ferritic steel other than bolts (small pipes excluded). The values hold "unless other
  values are required" for other reasons. Strength above the limit is possible with a
  justification: here it must be within the limit. Elongation is taken as a fraction;
* order of 10 November 1999: main primary and secondary circuits of pressurised water
  reactors in service: article 4 (pressure reached), 13-II (flaws), 15-I (interval) and
  15-III (test). Article 15 also asks for inspections and witnesses, article 13 for crack
  removal, and article 4 for a file that justifies the values: all that is evidence. Article 3
  leaves small pipes out of most of the order: the rule here is not for them.

The factors on flaws are used as given factors of margin, for each situation category.
Article 13 asks that the risk be absent with loads multiplied by the factor: here the
analysis gives, for each category, the factor that the part can stand. The extension of
the interval (article 15-I) and earlier tests (article 16) are not modelled. The order of
2015 does not apply its technical articles to containment buildings (article 1).

## Tags

nuclear pressure equipment, ESPN, hydrostatic test, toughness, flaw, regulation

## Summary

- Contents: pressure equipment rules by country (France: orders of 1999 and 2015)
- Results: compliance, with the evidence left visible

## Field

ANZSRC 2020 `401906`
-/

@[expose] public section

namespace Englib

namespace Nuclear

/-- **The check proves compliance** with this rule. -/
theorem FerriticSteel.complies {s : FerriticSteel} {R : MaterialRegulation} (h : R.Holds s) :
    R.rule.Complies s := by
  intro r hr _
  simp only [MaterialRegulation.rule, List.mem_singleton] at hr
  subst hr
  exact h

/-- **The check leaves only the evidence.** -/
theorem CircuitInService.compliesGiven {c : CircuitInService} {R : CircuitRegulation}
    (h : R.Check c) : R.rule.CompliesGiven [R.remainingRef] c := by
  intro r hr he _
  simp only [CircuitRegulation.rule, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2
  · simp at he

end Nuclear

end Englib
