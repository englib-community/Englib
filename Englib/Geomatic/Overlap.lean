/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Geomatic.Overlap.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Forward overlap of aerial photographs

A camera with the focal length `f` and the image side `s`, flown at the height `H`, covers the
ground length `G = s H / f`; taking photographs every `B` metres gives the forward overlap
`1 − B / G = 1 − B f / (s H)`. Flying higher gives more overlap.

## Main definitions

* `Overlap.coverage`.
* `Overlap.overlap`.

## Main statements

* `Overlap.overlap_mono`: **flying higher gives more overlap**.

## Implementation notes

Vertical photographs over flat ground; relief and tilt change the overlap, which the flight
plan must cover with a margin.

## Tags

photogrammetry, forward overlap, air base, flight planning

## Summary

- Contents: forward overlap of aerial photographs
- Results: **flying higher gives more overlap**

## Field

ANZSRC 2020 `401304`
-/

@[expose] public section

namespace Englib

namespace Overlap

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Ground length covered (m): image side `s` (mm), height `H` (m), focal length `f` (mm). -/
def coverage (s H f : K) : K := s * H / f

/-- The checker's `coverageQ` (over `ℚ`, in `Defs`) is `coverage`. -/
theorem coverageQ_eq (s H f : ℚ) :
    coverageQ s H f = coverage s H f := rfl

/-- Forward overlap: air base `B` (m). -/
def overlap (B s H f : K) : K := 1 - B * f / (s * H)

/-- The checker's `overlapQ` (over `ℚ`, in `Defs`) is `overlap`. -/
theorem overlapQ_eq (B s H f : ℚ) :
    overlapQ B s H f = overlap B s H f := rfl

/-- **Flying higher gives more overlap.** -/
theorem overlap_mono {B s H H' f : K} (hBf : 0 ≤ B * f) (hs : 0 < s) (hH : 0 < H) (h : H ≤ H') :
    overlap B s H f ≤ overlap B s H' f := by
  unfold overlap
  have := div_le_div_of_nonneg_left hBf (mul_pos hs hH) (mul_le_mul_of_nonneg_left h hs.le)
  linarith

end Overlap

end Englib
