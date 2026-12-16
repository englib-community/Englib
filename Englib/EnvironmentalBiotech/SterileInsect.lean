/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.EnvironmentalBiotech.SterileInsect.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Sterile insect releases

Releasing `S` sterile males among `W` wild ones leaves the share `W / (W + S)` of matings fertile,
with equal competitiveness. More sterile males never raise it.

## Main definitions

* `SterileInsect.fertile`.

## Main statements

* `SterileInsect.fertile_anti`: **more sterile males, fewer fertile matings**.

## Implementation notes

Equal mating competitiveness and full mixing; released males are often less competitive, which
the release ratio must allow for.

## Tags

sterile insect technique, biological control, release ratio

## Summary

- Contents: share of fertile matings
- Results: **more sterile males, fewer fertile matings**

## Field

ANZSRC 2020 `410302`
-/

@[expose] public section

namespace Englib

namespace SterileInsect

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Share of fertile matings: wild males `W`, sterile males `S`. -/
def fertile (W S : K) : K := W / (W + S)

/-- The checker's `fertileQ` (over `ℚ`, in `Defs`) is `fertile`. -/
theorem fertileQ_eq (W S : ℚ) :
    fertileQ W S = fertile W S := rfl

/-- **More sterile males, fewer fertile matings.** -/
theorem fertile_anti {W S S' : K} (hW : 0 ≤ W) (hpos : 0 < W + S) (h : S ≤ S') :
    fertile W S' ≤ fertile W S :=
  div_le_div_of_nonneg_left hW hpos (by linarith)

end SterileInsect

end Englib
