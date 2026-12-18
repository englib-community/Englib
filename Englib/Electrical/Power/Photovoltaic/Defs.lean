/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Solar modules in a string: definitions

The definitions of `Englib.Electrical.Power.Photovoltaic` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400808`
-/

@[expose] public section

namespace Englib

namespace Photovoltaic

/-- Open-circuit voltage (V) of a module at temperature `T`: `Voc (1 + β (T - Tref))`; `β` (1/K) is
negative for silicon. -/
def voc (Voc β Tref T : Rat) : Rat := Voc * (1 + β * (T - Tref))

/-- Most modules in one string, `⌊Vmax / v⌋`, as core Lean computes it. Over `Rat`, the model's
`maxSeries` (`maxSeriesQ_eq`); written by hand. -/
def maxSeriesQ (Vmax v : Rat) : Nat := (Vmax / v).floor.toNat

end Photovoltaic

end Englib

