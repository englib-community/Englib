/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Environmental.DrinkingWater.Defs
public import Englib.Core.Compliance
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith

/-!
# Parametric values of drinking water

A regulation of drinking water sets parametric values: the most of a substance a litre may
contain. Some depend on the date (a value tightened after a transition) or on where the sample is
taken, and some combine two substances. The rule is generic; a regulation enters as data, found
by jurisdiction and name. Concentrations are in mg/L.

## Main definitions

* `DrinkingWater.Parameter`, `DrinkingWater.Sample`: a sample with its date, its place and the
  concentrations measured.
* `DrinkingWater.Clause`: a parametric value in force between two dates, the combined nitrate and
  nitrite condition, or a value at the outlet of a treatment works.
* `DrinkingWater.Regulation`, `DrinkingWater.Regulation.rule`, `DrinkingWater.Regulation.Check`;
  `DrinkingWater.regulations`: the texts transcribed.

## Main statements

* `DrinkingWater.Regulation.complies`: **the check gives compliance** with every clause that
  applies to the sample.
* `DrinkingWater.nitrate_nitrite_bound`: under the combined condition, nitrate is at most its
  parametric value whatever the nitrite.

## Implementation notes

European Union: Directive (EU) 2020/2184 of 16 December 2020 on the quality of water intended for
human consumption, Annex I, Part B, in our own words. Source read: the English text published by
the Publications Office of the EU (CELEX 32020L2184), on 14 December 2026. Transcribed: nitrate
(50 mg/L), nitrite (0.50 mg/L; 0.10 mg/L ex water treatment works), the condition
`[nitrate]/50 + [nitrite]/3 ≤ 1`, arsenic (10 µg/L), antimony (10 µg/L), benzene (1.0 µg/L) and
lead (10 µg/L until 12 January 2036, then 5 µg/L; the text says 5 µg/L "shall be met, at the
latest, by" that date, read here as: from that date).

Dates are numbers `yyyymmdd`. Not covered: the other parameters, the points where compliance is
assessed (Article 6), the sampling and analysis rules (Annexes II and III), derogations
(Article 15), remedial action, and Member States' own stricter values. A parameter not measured
is not checked. Not reviewed by a lawyer or a water quality expert.

## Tags

drinking water, parametric value, nitrate, lead, regulation, compliance

## Summary

- Contents: parametric values of drinking water, jurisdiction as data; EU: Directive (EU)
  2020/2184, Annex I, Part B (nitrate, nitrite, arsenic, antimony, benzene, lead)
- Results: compliance of a sample with every clause that applies; the combined nitrate and
  nitrite condition

## Field

ANZSRC 2020 `401199`
-/

@[expose] public section

namespace Englib

namespace DrinkingWater

/-- **The check gives compliance** with every clause that applies to the sample. -/
theorem Regulation.complies {R : Regulation} {s : Sample} (h : R.Check s) : R.rule.Complies s := by
  intro r hr
  simp only [Regulation.rule, List.mem_map] at hr
  obtain ⟨c, hc, rfl⟩ := hr
  exact h c hc

/-- Under the combined condition, nitrate is at most `n` whatever the (non-negative) nitrite. -/
theorem nitrate_nitrite_bound {x y n m : ℚ} (hn : 0 < n) (hm : 0 < m) (hy : 0 ≤ y)
    (h : x / n + y / m ≤ 1) : x ≤ n := by
  have : 0 ≤ y / m := div_nonneg hy hm.le
  have hx : x / n ≤ 1 := by linarith
  rwa [div_le_one hn] at hx

end DrinkingWater

end Englib
