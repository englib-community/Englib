/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat

/-!
# Operating ranges: is each part rated for where it is used?

A part's datasheet gives the range of conditions it is made for: temperature, humidity,
altitude, vibration, radiation dose. Where it is used, the conditions vary over a range too
(the *environment*: inside a box near a heater, outdoors in winter). The part is fit for the
place when its rated range covers the whole environment range, for every condition.

## Main definitions

* `OperatingRange.Range`: a range `lo` to `hi`.
* `OperatingRange.Range.Covers r e`: the rated range `r` contains the environment range `e`.

## Main statements

* `OperatingRange.Range.Covers.mem`: **every value the environment reaches is within the
  rating.**

## Implementation notes

One condition at a time: a part rated for 85 °C at low humidity may not take 85 °C at high
humidity. Combined ratings need their own model.

## Tags

operating range, environmental envelope, rating, temperature range, qualification

## Summary

- Contents: parts rated for where they are used
- Results: **every value the place reaches is within the rating**

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.OperatingRange

/-- A range of values, from `lo` to `hi`. -/
structure Range where
  /-- Lowest value. -/
  lo : ℚ
  /-- Highest value. -/
  hi : ℚ
  deriving DecidableEq, Repr

namespace Range

/-- `x` is in the range. -/
def Mem (r : Range) (x : ℚ) : Prop := r.lo ≤ x ∧ x ≤ r.hi

/-- The rated range `r` contains the environment range `e`. -/
def Covers (r e : Range) : Prop := r.lo ≤ e.lo ∧ e.hi ≤ r.hi

instance (r e : Range) : Decidable (r.Covers e) := by unfold Covers; infer_instance

/-- **Every value the environment reaches is within the rating.** -/
theorem Covers.mem {r e : Range} (h : r.Covers e) {x : ℚ} (hx : e.Mem x) : r.Mem x :=
  ⟨h.1.trans hx.1, hx.2.trans h.2⟩

end Range

end Englib.OperatingRange
