/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Electronics.ESeries.Defs
public import Englib.Core.Catalog
public import Mathlib.Data.Rat.Defs

/-!
# The E series of preferred values (resistors, capacitors)

Resistors and capacitors are sold in the values of the *E series*: E6, E12, E24 (two digits)
and E48, E96 (three digits), repeated in every power of ten. A resistor of 4.7 kΩ is an E12
(and E24) value; one of 4.75 kΩ is an E96 value; one of 4.71 kΩ is in no series and cannot be
bought off the shelf.

Each series usually comes with a tolerance: 20% for E6, 10% for E12, 5% for E24, 2% for E48,
1% for E96. A part's real tolerance is printed on it and may be tighter.

## Main definitions

* `ESeries`: the series E6, E12, E24, E48, E96, with `ESeries.mantissas` (one power of ten) and
  `ESeries.tolerancePct`.
* `ESeries.resistors`: the catalog of resistor values from 1 Ω to 9.76 MΩ.
* `ESeries.valueName`: how a value is written, such as `4.7 kΩ`.

## Source

The values for one power of ten and the usual tolerances are those of IEC 60063:2015 (third
edition), *as listed* on https://en.wikipedia.org/wiki/E_series_of_preferred_numbers (read on
2026-12-09). They have not yet been checked against the standard itself: `CatalogSource.secondary`.

## Tags

E series, preferred numbers, resistor, capacitor, IEC 60063, catalog

## Summary

- Contents: the resistor values sold (E6 to E96, IEC 60063)
- Results: catalog data; values from a secondary source, to be checked

## Field

ANZSRC 2020 `400999`
-/

@[expose] public section

namespace Englib

namespace ESeries

end ESeries

end Englib
