/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Room for the tool around each fastener

A socket or a hex key must fit over each bolt. Seen from above, the tool takes a circle around
the bolt (the socket's outside radius); above the bolt it needs a free height (the tool's
length). Obstacles near the bolt (walls, pipes, other parts) are circles in the same view.

The check: every obstacle is far enough from every bolt that the two circles do not overlap,
and every bolt has the free height its tool needs.

## Main definitions

* `ToolRoom.Site`: a bolt: its position, the radius of its tool, its free height and the tool's
  length.
* `ToolRoom.Obstacle`: a circle that the tool must not touch.
* `ToolRoom.Clear`: every bolt has room (the claim).
* `ToolRoom.FastCheck`: what the checker computes: obstacles sorted along `x`, and for each bolt
  only the obstacles within reach along `x` are compared.

## Main statements

* `ToolRoom.fastCheck_clear`: **the fast check implies that every bolt has room.**

## Implementation notes

All bolts point the same way, and the obstacles listed are those that stand in the tool's
height range. The cost is the sorting check plus, for each bolt, the obstacles within reach
along `x`: not every pair.

## Tags

tool access, clearance, socket, assembly, maintenance, sweep

## Summary

- Contents: room for a socket or key over each bolt
- Results: **no obstacle in the tool's way, enough height**; checked without comparing every pair

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.ToolRoom

/-- A bolt and its tool. -/
structure Site where
  /-- Position. -/
  x : ℚ
  /-- Position. -/
  y : ℚ
  /-- Radius the tool takes around the bolt. -/
  r : ℚ
  /-- Free height above the bolt. -/
  headroom : ℚ
  /-- Length of the tool. -/
  length : ℚ
  deriving DecidableEq, Repr, Inhabited

/-- An obstacle: a circle the tool must not overlap. -/
structure Obstacle where
  /-- Centre. -/
  x : ℚ
  /-- Centre. -/
  y : ℚ
  /-- Radius. -/
  r : ℚ
  deriving DecidableEq, Repr, Inhabited

/-- The tool's circle and the obstacle do not overlap: the distance between centres is at least
the sum of the radii (compared on squares). -/
def Far (s : Site) (o : Obstacle) : Prop := (s.r + o.r) ^ 2 ≤ (s.x - o.x) ^ 2 + (s.y - o.y) ^ 2

instance (s : Site) (o : Obstacle) : Decidable (Far s o) := by unfold Far; infer_instance

/-- **Every bolt has room**: its tool fits in its free height, and no obstacle overlaps its
tool's circle. -/
def Clear {n : ℕ} (sites : Fin n → Site) (obs : Array Obstacle) : Prop :=
  ∀ i, (sites i).length ≤ (sites i).headroom ∧ ∀ o ∈ obs.toList, Far (sites i) o

/-- The `x` of obstacle `k`. -/
def ox (obs : Array Obstacle) (k : ℕ) : ℚ := (obs.getD k default).x

/-- **What the checker computes.** The obstacles are sorted along `x`, their radii are between 0
and `rmax`, and for each bolt `i` the obstacles from `lo i` to `hi i` (not included) are
compared one by one; the obstacle just before `lo i` and the one at `hi i` are farther along
`x` than the bolt's reach `r + rmax`. -/
def FastCheck {n : ℕ} (sites : Fin n → Site) (obs : Array Obstacle) (rmax : ℚ)
    (lo hi : Fin n → ℕ) : Prop :=
  (∀ k ∈ List.range obs.size, k + 1 < obs.size → ox obs k ≤ ox obs (k + 1)) ∧
  (∀ o ∈ obs.toList, 0 ≤ o.r ∧ o.r ≤ rmax) ∧
  ∀ i, let s := sites i
    0 ≤ s.r ∧ s.length ≤ s.headroom ∧ lo i ≤ hi i ∧ hi i ≤ obs.size ∧
    (lo i = 0 ∨ ox obs (lo i - 1) + (s.r + rmax) ≤ s.x) ∧
    (hi i = obs.size ∨ s.x + (s.r + rmax) ≤ ox obs (hi i)) ∧
    ∀ k ∈ List.range' (lo i) (hi i - lo i), Far s (obs.getD k default)

instance {n : ℕ} (sites : Fin n → Site) (obs : Array Obstacle) (rmax : ℚ) (lo hi : Fin n → ℕ) :
    Decidable (FastCheck sites obs rmax lo hi) := by
  unfold FastCheck; infer_instance

/-- Sorted neighbours give sorted pairs. -/
theorem ox_mono {obs : Array Obstacle}
    (h : ∀ k ∈ List.range obs.size, k + 1 < obs.size → ox obs k ≤ ox obs (k + 1)) :
    ∀ d j, j + d < obs.size → ox obs j ≤ ox obs (j + d) := by
  intro d
  induction d with
  | zero => intro j _; exact le_rfl
  | succ d ih =>
    intro j hj
    have h1 := ih j (by omega)
    have h2 := h (j + d) (List.mem_range.2 (by omega)) (by omega)
    rw [show j + (d + 1) = j + d + 1 by omega]
    exact h1.trans h2

/-- An obstacle at least `s.r + o.r` away along `x` is far. -/
theorem far_of_dx {s : Site} {o : Obstacle} (hs : 0 ≤ s.r) (ho : 0 ≤ o.r)
    (h : s.r + o.r ≤ |s.x - o.x|) : Far s o := by
  unfold Far
  have h0 : 0 ≤ s.r + o.r := by linarith
  have : (s.r + o.r) ^ 2 ≤ |s.x - o.x| ^ 2 := pow_le_pow_left₀ h0 h 2
  rw [sq_abs] at this
  nlinarith [sq_nonneg (s.y - o.y)]

/-- **The fast check implies that every bolt has room.** -/
theorem fastCheck_clear {n : ℕ} {sites : Fin n → Site} {obs : Array Obstacle} {rmax : ℚ}
    {lo hi : Fin n → ℕ} (h : FastCheck sites obs rmax lo hi) : Clear sites obs := by
  obtain ⟨hsort, hr, hsite⟩ := h
  intro i
  obtain ⟨hsr, hlen, hlohi, hhi, hlo', hhi', hwin⟩ := hsite i
  refine ⟨hlen, fun o ho => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 ho
  rw [Array.length_toList] at hk
  have hget : (obs.toList[k]'(by rw [Array.length_toList]; exact hk)) = obs.getD k default := by
    simp [Array.getD, hk]
  rw [hget]
  have hor := hr (obs.getD k default) (by rw [← hget]; exact List.getElem_mem _)
  by_cases h1 : k < lo i
  · -- before the window: far to the left
    rcases hlo' with h0 | hb
    · omega
    · have hm := ox_mono hsort (lo i - 1 - k) k (by omega)
      rw [show k + (lo i - 1 - k) = lo i - 1 by omega] at hm
      apply far_of_dx hsr hor.1
      have : (sites i).r + (obs.getD k default).r ≤ (sites i).x - (obs.getD k default).x := by
        unfold ox at hm hb; linarith [hor.2]
      exact this.trans (le_abs_self _)
  · by_cases h2 : hi i ≤ k
    · -- after the window: far to the right
      rcases hhi' with h0 | hb
      · omega
      · have hm := ox_mono hsort (k - hi i) (hi i) (by omega)
        rw [show hi i + (k - hi i) = k by omega] at hm
        apply far_of_dx hsr hor.1
        have : (sites i).r + (obs.getD k default).r ≤ (obs.getD k default).x - (sites i).x := by
          unfold ox at hm hb; linarith [hor.2]
        rw [abs_sub_comm]
        exact this.trans (le_abs_self _)
    · exact hwin k (List.mem_range'_1.2 ⟨by omega, by omega⟩)

end Englib.ToolRoom
