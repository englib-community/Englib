/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Init

/-!
# Materials that answer less and less, or more and more: definitions

The definitions of `Englib.Core.FiniteElement.SecantLaw` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

/-- A material whose flux is `ν(|g|²) g` for a slope `g`. The coefficient `ν` is given as a function
of `s = |g|²`: its value at `s = 0`, then points `(s, ν)` with growing `s`. Between two points it is
linear in `s`, and after the last one it is constant. -/
structure SecantLaw where
  /-- The coefficient at slope 0. -/
  start : Rat
  /-- The points `(s, ν)`, with growing `s > 0`. -/
  knots : List (Rat × Rat)

namespace SecantLaw

/-- The coefficient at `s`, from the point `(s0, v0)` on. -/
def valFrom (s0 v0 : Rat) : List (Rat × Rat) → Rat → Rat
  | [], _ => v0
  | (s1, v1) :: L, s =>
    if s ≤ s1 then v0 + (v1 - v0) / (s1 - s0) * (s - s0) else valFrom s1 v1 L s

/-- The integral of the coefficient from `s0` to `s`, from the point `(s0, v0)` on. -/
def sumFrom (s0 v0 : Rat) : List (Rat × Rat) → Rat → Rat
  | [], s => v0 * (s - s0)
  | (s1, v1) :: L, s =>
    if s ≤ s1 then v0 * (s - s0) + (v1 - v0) / (s1 - s0) * (s - s0) ^ 2 / 2
    else (v0 + v1) / 2 * (s1 - s0) + sumFrom s1 v1 L s

/-- The flux for a slope of size `√s` grows at least `m` times as fast as the slope, between two
points of the curve. -/
def rise (m s0 v0 s1 v1 : Rat) : Bool :=
  let b := (v1 - v0) / (s1 - s0)
  decide (m ≤ v0 + 2 * b * s0) && decide (m ≤ v1 + 2 * b * s1)

/-- The flux grows at least `m` times as fast as the slope on the whole curve from `(s0, v0)` on,
and the coefficient is at least `m`. -/
def risesFrom (m s0 v0 : Rat) : List (Rat × Rat) → Bool
  | [] => decide (m ≤ v0)
  | (s1, v1) :: L => decide (m ≤ v0) && decide (s0 < s1) && rise m s0 v0 s1 v1 &&
      risesFrom m s1 v1 L

/-- The checks of `strongAt` on the curve from `(s0, v0)` on, with `vt` the coefficient at `t`. -/
def strongFrom (m t vt s0 v0 : Rat) : List (Rat × Rat) → Bool
  | [] => decide (m ≤ v0) && decide (2 * m ≤ v0 + vt)
  | (s1, v1) :: L => decide (s0 < s1) && decide (2 * m ≤ v0 + vt) &&
      (rise m s0 v0 s1 v1 ||
        if s1 ≤ t then decide (v0 ≤ vt) && decide (v1 ≤ vt)
        else if t ≤ s0 then decide (vt ≤ v0) && decide (vt ≤ v1)
        else decide (v0 ≤ vt) && decide (vt ≤ v1)) &&
      strongFrom m t vt s1 v1 L

variable (A : SecantLaw)

/-- The coefficient `ν` at `s = |g|²`. -/
def val (s : Rat) : Rat := valFrom 0 A.start A.knots s

/-- The energy per volume `½ ∫ ν`, from 0 to `s = |g|²`. -/
def energy (s : Rat) : Rat := sumFrom 0 A.start A.knots s / 2

/-- The flux always grows with the slope, and the coefficient is never below 0: a curve that a
material can have. -/
def rises (m : Rat) : Bool := risesFrom m 0 A.start A.knots

/-- From the slope with `|g|² = t`, the flux changes at least `m` times as fast as the slope, for
every other slope (`SecantLaw.strong`). -/
def strongAt (m t : Rat) : Bool :=
  decide (0 ≤ t) && decide (m ≤ A.val t) && strongFrom m t (A.val t) 0 A.start A.knots

/-- The smallest growth of the flux over the whole curve: the least of the slopes at the points. -/
def leastRise : Rat :=
  let rec
    /-- The same from the point `(s0, v0)` on. -/
    go (s0 v0 : Rat) : List (Rat × Rat) → Rat
    | [] => v0
    | (s1, v1) :: L =>
      let b := (v1 - v0) / (s1 - s0)
      min (min v0 (min (v0 + 2 * b * s0) (v1 + 2 * b * s1))) (go s1 v1 L)
  go 0 A.start A.knots

/-- The smallest coefficient at the points. -/
def leastVal : Rat := A.knots.foldl (fun m p => min m p.2) A.start

/-- Number of steps in which `best` looks for a larger growth. -/
def steps : Nat := 16

/-- A growth `m` for which `strongAt m t` holds: the largest of a few between `leastRise` and the
mean of the smallest coefficient and the one at `t`. Any answer is checked again. -/
def best (t : Rat) : Rat :=
  let lo := A.leastRise
  let hi := (A.leastVal + A.val t) / 2
  let rec
    /-- The largest growth that holds among the first steps above `lo`. -/
    go : Nat → Rat
    | 0 => lo
    | j + 1 =>
      let m := lo + (hi - lo) * ((j + 1 : Nat) : Rat) / (steps : Rat)
      if A.strongAt m t then m else go j
  if hi ≤ lo then lo else go steps

end SecantLaw

end Englib
