/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Logic levels: does a chip read another chip's output right?: definitions

The definitions of `Englib.Electronics.LogicLevels` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400999`
-/

@[expose] public section

namespace Englib.LogicLevels

/-- An output's levels (V). -/
structure Output where
  /-- Largest low output. -/
  vol : Rat
  /-- Smallest high output. -/
  voh : Rat
  /-- Largest high output (usually the driver's supply). -/
  top : Rat
  deriving DecidableEq, Repr

/-- An input's levels (V). -/
structure Input where
  /-- Largest voltage read as low. -/
  vil : Rat
  /-- Smallest voltage read as high. -/
  vih : Rat
  /-- Largest voltage the input takes without damage. -/
  vmax : Rat
  deriving DecidableEq, Repr

/-- Low threshold of a TTL input (V). -/
def ttlVil : Rat := 4 / 5

/-- High threshold of a TTL input (V). -/
def ttlVih : Rat := 2

/-- Low threshold of a CMOS input, as a share of its supply. -/
def cmosVilShare : Rat := 3 / 10

/-- High threshold of a CMOS input, as a share of its supply. -/
def cmosVihShare : Rat := 7 / 10

/-- A TTL input (0.8 V and 2 V), with its largest input voltage `vmax`. -/
def Input.ttl (vmax : Rat) : Input := ⟨ttlVil, ttlVih, vmax⟩

/-- A CMOS input on supply `vdd` (30% and 70% of `vdd`), with its largest input voltage
`vmax`. -/
def Input.cmos (vdd vmax : Rat) : Input := ⟨cmosVilShare * vdd, cmosVihShare * vdd, vmax⟩

/-- **The check**: both noise margins are at least `margin`, and the output's top is at most the
input's largest voltage. -/
def Ok (o : Output) (i : Input) (margin : Rat) : Prop :=
  i.vih + margin ≤ o.voh ∧ o.vol + margin ≤ i.vil ∧ o.top ≤ i.vmax

instance (o : Output) (i : Input) (margin : Rat) : Decidable (Ok o i margin) := by
  unfold Ok; infer_instance

end Englib.LogicLevels
