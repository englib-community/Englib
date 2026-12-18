/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Room for the tool around each fastener: definitions

The definitions of `Englib.Practice.ToolRoom` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.ToolRoom

/-- A bolt and its tool. -/
structure Site where
  /-- Position. -/
  x : Rat
  /-- Position. -/
  y : Rat
  /-- Radius the tool takes around the bolt. -/
  r : Rat
  /-- Free height above the bolt. -/
  headroom : Rat
  /-- Length of the tool. -/
  length : Rat
  deriving DecidableEq, Repr, Inhabited

/-- An obstacle: a circle the tool must not overlap. -/
structure Obstacle where
  /-- Centre. -/
  x : Rat
  /-- Centre. -/
  y : Rat
  /-- Radius. -/
  r : Rat
  deriving DecidableEq, Repr, Inhabited

/-- The tool's circle and the obstacle do not overlap: the distance between centres is at least
the sum of the radii (compared on squares). -/
def Far (s : Site) (o : Obstacle) : Prop := (s.r + o.r) ^ 2 ≤ (s.x - o.x) ^ 2 + (s.y - o.y) ^ 2

instance (s : Site) (o : Obstacle) : Decidable (Far s o) := by unfold Far; infer_instance

/-- **Every bolt has room**: its tool fits in its free height, and no obstacle overlaps its
tool's circle. -/
def Clear {n : Nat} (sites : Fin n → Site) (obs : Array Obstacle) : Prop :=
  ∀ i, (sites i).length ≤ (sites i).headroom ∧ ∀ o ∈ obs.toList, Far (sites i) o

/-- The `x` of obstacle `k`. -/
def ox (obs : Array Obstacle) (k : Nat) : Rat := (obs.getD k default).x

/-- **What the checker computes.** The obstacles are sorted along `x`, their radii are between 0
and `rmax`, and for each bolt `i` the obstacles from `lo i` to `hi i` (not included) are
compared one by one; the obstacle just before `lo i` and the one at `hi i` are farther along
`x` than the bolt's reach `r + rmax`. -/
def FastCheck {n : Nat} (sites : Fin n → Site) (obs : Array Obstacle) (rmax : Rat)
    (lo hi : Fin n → Nat) : Prop :=
  (∀ k ∈ List.range obs.size, k + 1 < obs.size → ox obs k ≤ ox obs (k + 1)) ∧
  (∀ o ∈ obs.toList, 0 ≤ o.r ∧ o.r ≤ rmax) ∧
  ∀ i, let s := sites i
    0 ≤ s.r ∧ s.length ≤ s.headroom ∧ lo i ≤ hi i ∧ hi i ≤ obs.size ∧
    (lo i = 0 ∨ ox obs (lo i - 1) + (s.r + rmax) ≤ s.x) ∧
    (hi i = obs.size ∨ s.x + (s.r + rmax) ≤ ox obs (hi i)) ∧
    ∀ k ∈ List.range' (lo i) (hi i - lo i), Far s (obs.getD k default)

instance {n : Nat} (sites : Fin n → Site) (obs : Array Obstacle) (rmax : Rat)
    (lo hi : Fin n → Nat) :
    Decidable (FastCheck sites obs rmax lo hi) := by
  unfold FastCheck; infer_instance

end Englib.ToolRoom

