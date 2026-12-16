/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Electronics.Components.Defs
public import Englib.Core.Catalog
public import Mathlib.Data.Rat.Defs

/-!
# Common electronic parts and their maximum ratings

Many circuits use the same few parts: the 1N4001–1N4007 rectifier diodes, the 1N4148 signal
diode, the 2N2222, 2N2907 and BC548 transistors, the NE555 timer. This catalog gives each its
kind and its main maximum ratings, so a design can name the part ("1N4007") and a check can
read its ratings, or propose another part of the same kind.

Ratings, one unit each: `voltage` (V: reverse voltage of a diode, collector–emitter voltage of
a transistor, highest supply of a timer), `current` (A: average forward current of a diode,
collector current of a transistor, output current of a timer), `power` (W, in free air at
25 °C where the source says so), `temperature` (°C, highest operating temperature).

## Main definitions

* `Components.Part`: a part's kind and ratings.
* `Components.parts`: the catalog.
* `Components.Part.rating?`: one rating of a part.

## Source

Wikipedia pages of each part, read on 2026-12-09: "1N400x rectifier diodes", "1N4148 signal
diode", "2N2222", "2N2907", "BC548", "555 timer IC" (the bipolar NE555). These pages quote
makers' datasheets; a real part's datasheet may differ by maker. The catalog is `secondary`.

## Tags

diode, transistor, timer, maximum ratings, catalog, 1N4007, 2N2222, NE555

## Summary

- Contents: common parts (1N4007, 2N2222A, NE555, …) and their maximum ratings (catalog)
- Results: catalog data; secondary source, to be checked

## Field

ANZSRC 2020 `400999`
-/

@[expose] public section

namespace Englib.Components

end Englib.Components
