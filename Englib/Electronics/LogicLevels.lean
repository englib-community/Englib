/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith

/-!
# Logic levels: does a chip read another chip's output right?

A digital output sends a *low* (at most `VOL` volts) or a *high* (at least `VOH`, at most its
supply). The input of the chip it drives reads anything up to `VIL` as low and anything from
`VIH` as high; it may be damaged above its largest input voltage. The *noise margins* are the
room left: `VOH − VIH` for a high, `VIL − VOL` for a low.

## Main definitions

* `LogicLevels.Output`, `LogicLevels.Input`: the levels from the datasheets.
* `LogicLevels.Input.ttl`, `LogicLevels.Input.cmos`: the usual input thresholds of TTL inputs
  (0.8 V and 2 V) and of CMOS inputs (30% and 70% of their supply).
* `LogicLevels.Ok`: both noise margins at least `margin`, and the output never above the
  input's largest voltage.

## Main statements

* `LogicLevels.reads_high`, `LogicLevels.reads_low`, `LogicLevels.no_overvoltage`: **every high
  the output can send is read as high, with the margin; every low as low; and none damages the
  input.**

## Source

The input thresholds: the table "Examples of binary logic levels" of the Wikipedia page "Logic
level" (read 2026-12-09). A real part's datasheet may differ: give its values instead.

## Tags

logic level, noise margin, TTL, CMOS, level shifter, interface

## Summary

- Contents: logic levels between chips (TTL, CMOS)
- Results: **every high read as high, every low as low, no overvoltage**

## Field

ANZSRC 2020 `400999`
-/

@[expose] public section

namespace Englib.LogicLevels

/-- An output's levels (V). -/
structure Output where
  /-- Largest low output. -/
  vol : ℚ
  /-- Smallest high output. -/
  voh : ℚ
  /-- Largest high output (usually the driver's supply). -/
  top : ℚ
  deriving DecidableEq, Repr

/-- An input's levels (V). -/
structure Input where
  /-- Largest voltage read as low. -/
  vil : ℚ
  /-- Smallest voltage read as high. -/
  vih : ℚ
  /-- Largest voltage the input takes without damage. -/
  vmax : ℚ
  deriving DecidableEq, Repr

/-- Low threshold of a TTL input (V). -/
def ttlVil : ℚ := 4 / 5

/-- High threshold of a TTL input (V). -/
def ttlVih : ℚ := 2

/-- Low threshold of a CMOS input, as a share of its supply. -/
def cmosVilShare : ℚ := 3 / 10

/-- High threshold of a CMOS input, as a share of its supply. -/
def cmosVihShare : ℚ := 7 / 10

/-- A TTL input (0.8 V and 2 V), with its largest input voltage `vmax`. -/
def Input.ttl (vmax : ℚ) : Input := ⟨ttlVil, ttlVih, vmax⟩

/-- A CMOS input on supply `vdd` (30% and 70% of `vdd`), with its largest input voltage
`vmax`. -/
def Input.cmos (vdd vmax : ℚ) : Input := ⟨cmosVilShare * vdd, cmosVihShare * vdd, vmax⟩

/-- **The check**: both noise margins are at least `margin`, and the output's top is at most the
input's largest voltage. -/
def Ok (o : Output) (i : Input) (margin : ℚ) : Prop :=
  i.vih + margin ≤ o.voh ∧ o.vol + margin ≤ i.vil ∧ o.top ≤ i.vmax

instance (o : Output) (i : Input) (margin : ℚ) : Decidable (Ok o i margin) := by
  unfold Ok; infer_instance

/-- **Every high the output sends is read as high, with the margin to spare.** -/
theorem reads_high {o : Output} {i : Input} {margin v : ℚ} (h : Ok o i margin)
    (hv : o.voh ≤ v) : i.vih + margin ≤ v := h.1.trans hv

/-- **Every low the output sends is read as low, with the margin to spare.** -/
theorem reads_low {o : Output} {i : Input} {margin v : ℚ} (h : Ok o i margin)
    (hv : v ≤ o.vol) : v + margin ≤ i.vil := by linarith [h.2.1]

/-- **No voltage the output sends damages the input.** -/
theorem no_overvoltage {o : Output} {i : Input} {margin v : ℚ} (h : Ok o i margin)
    (hv : v ≤ o.top) : v ≤ i.vmax := hv.trans h.2.2

end Englib.LogicLevels
