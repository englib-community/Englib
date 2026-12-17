/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Environmental.AirQuality.Defs
public import Englib.Core.Compliance
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Basic

/-!
# Limit values of ambient air quality

A limit value bounds the concentration of a pollutant averaged over a period (an hour, a day, a
calendar year) and allows it to be exceeded a given number of times per calendar year. The rule is
generic; a regulation enters as data, found by jurisdiction and name. Concentrations are in µg/m³.

## Main definitions

* `AirQuality.Pollutant`, `AirQuality.Period`, `AirQuality.Limit`, `AirQuality.Regulation`.
* `AirQuality.Series`: the averages of one pollutant over one period, for one calendar year at
  one sampling point.
* `AirQuality.exceedances`, `AirQuality.Limit.Holds`, `AirQuality.Regulation.rule`.
* `AirQuality.Regulation.Check`: a decidable check; `AirQuality.regulations`: the texts
  transcribed.

## Main statements

* `AirQuality.Regulation.complies`: **the check gives compliance** with every limit value of the
  regulation on that pollutant and period.

## Implementation notes

European Union: Directive (EU) 2024/2881 of 23 October 2024 on ambient air quality and cleaner
air for Europe, Annex I, Section 1, in our own words. Source read: the English text published by
the Publications Office of the EU (CELEX 32024L2881), on 14 December 2026. Two regulations:
`eu-2024-2881-2026` is Table 2, limit values to be attained by 11 December 2026;
`eu-2024-2881-2030` is Table 1, to be attained by 1 January 2030. Directive 2008/50/EC is repealed
by the same directive with effect from 12 December 2026 and is not transcribed.

Only the rows for PM2.5, PM10, nitrogen dioxide, sulphur dioxide and benzene are transcribed;
carbon monoxide (whose averaging rule is in a footnote), lead, the target values, the alert and
information thresholds, postponed deadlines (Article 18) and how sampling points are sited and
averages computed are not. **"Exceeded" is read as strictly above the limit value.** The
averages are inputs: that they were measured or modelled as the directive requires is evidence
outside this check. Not reviewed by a lawyer or an air quality expert.

## Tags

air quality, limit value, PM10, PM2.5, nitrogen dioxide, regulation, compliance

## Summary

- Contents: limit values of ambient air quality, jurisdiction as data; EU: Directive (EU)
  2024/2881, Annex I, Tables 1 and 2
- Results: compliance of a year of averages with every limit value on that pollutant and period

## Field

ANZSRC 2020 `401101`
-/

@[expose] public section

namespace Englib

namespace AirQuality

/-- **The check gives compliance** with every limit value of the regulation on that pollutant
and period. -/
theorem Regulation.complies {R : Regulation} {s : Series} (h : R.Check s) : R.rule.Complies s := by
  intro r hr
  simp only [Regulation.rule, List.mem_map] at hr
  obtain ⟨l, hl, rfl⟩ := hr
  exact h l hl

end AirQuality

end Englib
