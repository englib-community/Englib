/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Electronics.LogicLevels.Defs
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
