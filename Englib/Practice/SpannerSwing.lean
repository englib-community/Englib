/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Practice.ToolRoom
public import Mathlib.Tactic.Ring

/-!
# Room to swing a spanner

An open-end spanner turns a nut by swinging through an angle (for a hex nut, at least 30° or
60°, then it is moved back). Seen from above, looking down the bolt, the spanner's centre line
sweeps a slice of a disc: it starts along the direction `a`, ends along the direction `e`, and
reaches out to the spanner's length `L`. The spanner is a bar of half-width `w` around that
line. Obstacles (walls, pipes, other parts) are circles in the same view.

The check: no obstacle comes within `w` of the swept slice, so the spanner can swing without
touching it.

## Main definitions

* `SpannerSwing.Swing`: a bolt, the start and end directions of the swing, the spanner's length
  and half-width.
* `SpannerSwing.Swept`: the points the spanner's centre line passes over.
* `SpannerSwing.Clear`: every swing is clear of every obstacle (the claim).
* `SpannerSwing.checkB`: what the checker computes, as plain loops.

## Main statements

* `SpannerSwing.clear_of_checkB`: **when the checker says yes, every spanner can swing without
  touching any obstacle.**

## Implementation notes

Each obstacle is cleared in one of two ways, both exact over `ℚ` with no square roots:
* it is beyond the spanner's reach: `(L + ρ)² ≤ |d|²`, where `d` is the obstacle's centre seen
  from the bolt and `ρ` its radius plus `w`;
* a straight line keeps it apart from the slice. The line is built from at most two *walls* of
  the slice: the two sides of the slice (start and end directions), or a line `g · p = h` with
  `L² |g|² ≤ h²`, which no point within reach `L` crosses (the tangent to the circle of reach,
  pushed out a little). The untrusted search picks the walls and their weights.

The obstacles are sorted along `x` or `y` (the checker takes the axis along which the bolts and
obstacles are more spread out), and each bolt is compared only with the obstacles within reach
along that axis.

The swing is at most half a turn. The spanner is taken as a bar of the same half-width all
along: give the half-width of its widest part (usually the head). All bolts point the same way,
and the obstacles listed are those at the height of the spanner.

## Tags

tool access, clearance, spanner, wrench, swing, assembly, maintenance

## Summary

- Contents: room to swing an open-end spanner around each bolt
- Results: **no obstacle in the slice the spanner sweeps**; each obstacle out of reach or kept apart
  by a straight line

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.SpannerSwing

open ToolRoom (Obstacle)

/-- A plane vector (or point), in the view from above. -/
abbrev Vec := ℚ × ℚ

/-- Dot product. -/
def dot (a b : Vec) : ℚ := a.1 * b.1 + a.2 * b.2

/-- Cross product (positive when `b` is counterclockwise from `a`). -/
def cross (a b : Vec) : ℚ := a.1 * b.2 - a.2 * b.1

/-- Squared length. -/
def len2 (a : Vec) : ℚ := dot a a

/-- A bolt and the swing of its spanner. -/
structure Swing where
  /-- Position of the bolt. -/
  x : ℚ
  /-- Position of the bolt. -/
  y : ℚ
  /-- Direction of the spanner at the start of the swing (any length). -/
  a : Vec
  /-- Direction of the spanner at the end of the swing (any length), counterclockwise from
  `a` by at most half a turn. -/
  e : Vec
  /-- Length of the spanner, from the bolt's centre to the far end. -/
  L : ℚ
  /-- Half the width of the spanner's widest part. -/
  w : ℚ
  deriving Repr, Inhabited

/-- The points (seen from the bolt) that the spanner's centre line passes over: between the
start and end directions, and within the spanner's length. -/
def Swept (s : Swing) (p : Vec) : Prop :=
  (∃ t u : ℚ, 0 ≤ t ∧ 0 ≤ u ∧ p = (t * s.a.1 + u * s.e.1, t * s.a.2 + u * s.e.2)) ∧
    len2 p ≤ s.L ^ 2

/-- The centre of an obstacle, seen from the bolt. -/
def rel (s : Swing) (o : Obstacle) : Vec := (o.x - s.x, o.y - s.y)

/-- **Every spanner can swing**: every point its centre line passes over is at least the
obstacle's radius plus the spanner's half-width from the obstacle's centre (compared on
squares). It says nothing about the spanner's grip on the nut or the force needed. -/
def Clear {n : ℕ} (sw : Fin n → Swing) (obs : Array Obstacle) : Prop :=
  ∀ i, ∀ o ∈ obs.toList, ∀ p, Swept (sw i) p →
    (o.r + (sw i).w) ^ 2 ≤ len2 (p.1 - (rel (sw i) o).1, p.2 - (rel (sw i) o).2)

/-- A wall: the points `p` with `g · p ≤ h`. -/
abbrev Wall := Vec × ℚ

/-- The wall along the start direction (the slice is on its counterclockwise side). -/
def side1 (s : Swing) : Vec := (s.a.2, -s.a.1)

/-- The wall along the end direction. -/
def side2 (s : Swing) : Vec := (-s.e.2, s.e.1)

/-- A wall that the slice cannot cross: `h ≥ 0`, and either it is beyond the reach
(`L² |g|² ≤ h²`) or it is one of the two sides. -/
def wallOk (s : Swing) (c : Wall) : Bool :=
  decide (0 ≤ c.2) &&
    (decide (s.L ^ 2 * len2 c.1 ≤ c.2 ^ 2) || c.1 == side1 s || c.1 == side2 s)

/-- A squared length is not negative. -/
theorem len2_nonneg (a : Vec) : 0 ≤ len2 a := by
  unfold len2 dot; nlinarith [sq_nonneg a.1, sq_nonneg a.2]

/-- `(a · b)² ≤ |a|² |b|²` (Cauchy–Schwarz in the plane). -/
theorem dot_sq_le (a b : Vec) : dot a b ^ 2 ≤ len2 a * len2 b := by
  unfold len2 dot; nlinarith [sq_nonneg (a.1 * b.2 - a.2 * b.1)]

/-- **A good wall holds every swept point.** -/
theorem wall_holds {s : Swing} {c : Wall} (hx : 0 ≤ cross s.a s.e)
    (hc : wallOk s c = true) {p : Vec} (hp : Swept s p) : dot p c.1 ≤ c.2 := by
  obtain ⟨⟨t, u, ht, hu, rfl⟩, hlen⟩ := hp
  simp only [wallOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨h0, (hr | h1) | h2⟩ := hc
  · have hcs := dot_sq_le (t * s.a.1 + u * s.e.1, t * s.a.2 + u * s.e.2) c.1
    have hg : 0 ≤ len2 c.1 := len2_nonneg _
    have : dot (t * s.a.1 + u * s.e.1, t * s.a.2 + u * s.e.2) c.1 ^ 2 ≤ c.2 ^ 2 :=
      hcs.trans ((mul_le_mul_of_nonneg_right hlen hg).trans hr)
    nlinarith
  · rw [h1]; unfold side1 dot; unfold cross at hx; simp only; nlinarith [mul_nonneg hu hx]
  · rw [h2]; unfold side2 dot; unfold cross at hx; simp only; nlinarith [mul_nonneg ht hx]

/-- How an obstacle is cleared: `none` when it is beyond reach; `some (j, k, m, m')` when the
line `m g_j + m' g_k` (from walls `j` and `k`) keeps it apart. -/
abbrev Witness := Option (ℕ × ℕ × ℚ × ℚ)

/-- **The test for one obstacle** (centre `d` seen from the bolt, radius `ρ` with the
spanner's half-width added). -/
def avoid (s : Swing) (walls : Array Wall) (d : Vec) (ρ : ℚ) : Witness → Bool
  | none => decide ((s.L + ρ) ^ 2 ≤ len2 d)
  | some (j, k, m, m') =>
    let c := walls.getD j default
    let c' := walls.getD k default
    let W : Vec := (m * c.1.1 + m' * c'.1.1, m * c.1.2 + m' * c'.1.2)
    let H := m * c.2 + m' * c'.2
    decide (0 ≤ m) && decide (0 ≤ m') && decide (H < dot d W) &&
      decide (ρ ^ 2 * len2 W ≤ (dot d W - H) ^ 2)

/-- Every wall read from the list (or the default, `0 · p ≤ 0`) holds every swept point. -/
theorem getD_holds {s : Swing} {walls : Array Wall} (hx : 0 ≤ cross s.a s.e)
    (hw : ∀ c ∈ walls.toList, wallOk s c = true) {p : Vec} (hp : Swept s p) (j : ℕ) :
    dot p (walls.getD j default).1 ≤ (walls.getD j default).2 ∧
      0 ≤ (walls.getD j default).2 := by
  unfold Array.getD
  split
  · rename_i hj
    have hc := hw _ (Array.mem_toList_iff.2 (Array.getElem_mem hj))
    refine ⟨wall_holds hx hc hp, ?_⟩
    simp only [wallOk, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.1
  · change p.1 * 0 + p.2 * 0 ≤ 0 ∧ (0 : ℚ) ≤ 0
    simp

/-- **The test is sound**: an obstacle that passes is at least `ρ` from every swept point. -/
theorem avoid_sound {s : Swing} {walls : Array Wall} {d : Vec} {ρ : ℚ} {wt : Witness}
    (hL : 0 ≤ s.L) (hρ : 0 ≤ ρ) (hx : 0 ≤ cross s.a s.e)
    (hw : ∀ c ∈ walls.toList, wallOk s c = true) (h : avoid s walls d ρ wt = true)
    {p : Vec} (hp : Swept s p) : ρ ^ 2 ≤ len2 (p.1 - d.1, p.2 - d.2) := by
  cases wt with
  | none =>
    simp only [avoid, decide_eq_true_eq] at h
    have hlen := hp.2
    have hcs := dot_sq_le p (d.1 - p.1, d.2 - p.2)
    by_contra hlt
    push Not at hlt
    have hq : len2 (d.1 - p.1, d.2 - p.2) < ρ ^ 2 := by
      unfold len2 dot at hlt ⊢; simp only at hlt ⊢; nlinarith
    have hq0 : 0 ≤ len2 (d.1 - p.1, d.2 - p.2) := len2_nonneg _
    have hb : dot p (d.1 - p.1, d.2 - p.2) ^ 2 ≤ (s.L * ρ) ^ 2 := by
      rw [mul_pow]
      exact hcs.trans (mul_le_mul hlen hq.le hq0 (by positivity))
    have hb' : dot p (d.1 - p.1, d.2 - p.2) ≤ s.L * ρ := by
      nlinarith [mul_nonneg hL hρ]
    have hd : len2 d = len2 p + 2 * dot p (d.1 - p.1, d.2 - p.2) +
        len2 (d.1 - p.1, d.2 - p.2) := by
      unfold len2 dot; ring
    nlinarith
  | some q =>
    obtain ⟨j, k, m, m'⟩ := q
    simp only [avoid, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hm, hm'⟩, hH⟩, hsq⟩ := h
    obtain ⟨hj, hj0⟩ := getD_holds hx hw hp j
    obtain ⟨hk, hk0⟩ := getD_holds hx hw hp k
    set c := walls.getD j default
    set c' := walls.getD k default
    set W : Vec := (m * c.1.1 + m' * c'.1.1, m * c.1.2 + m' * c'.1.2)
    set H := m * c.2 + m' * c'.2
    have hpW : dot p W ≤ H := by
      have : dot p W = m * dot p c.1 + m' * dot p c'.1 := by simp only [W, dot]; ring
      rw [this]; nlinarith [mul_le_mul_of_nonneg_left hj hm, mul_le_mul_of_nonneg_left hk hm']
    have hH0 : 0 ≤ H := by positivity
    have hq : dot (d.1 - p.1, d.2 - p.2) W = dot d W - dot p W := by unfold dot; ring
    have hpos : 0 < dot (d.1 - p.1, d.2 - p.2) W := by rw [hq]; linarith
    have hcs := dot_sq_le (d.1 - p.1, d.2 - p.2) W
    have hW : 0 < len2 W := by
      by_contra h0
      have hW0 : len2 W = 0 := le_antisymm (not_lt.1 h0) (len2_nonneg _)
      have : W.1 = 0 ∧ W.2 = 0 := by
        unfold len2 dot at hW0; constructor <;> nlinarith [sq_nonneg W.1, sq_nonneg W.2]
      have : dot d W = 0 := by unfold dot; rw [this.1, this.2]; ring
      linarith
    have hsq' : (dot d W - H) ^ 2 ≤ dot (d.1 - p.1, d.2 - p.2) W ^ 2 := by
      rw [hq]; apply pow_le_pow_left₀ (by linarith); linarith
    have key : ρ ^ 2 * len2 W ≤ len2 (d.1 - p.1, d.2 - p.2) * len2 W :=
      hsq.trans (hsq'.trans hcs)
    have := le_of_mul_le_mul_right key hW
    have he : len2 (p.1 - d.1, p.2 - d.2) = len2 (d.1 - p.1, d.2 - p.2) := by
      unfold len2 dot; ring
    rw [he]; exact this

/-- The coordinate along the sorting axis: `y` when `useY`, else `x`. -/
def pick (useY : Bool) (v : Vec) : ℚ := if useY then v.2 else v.1

/-- The sorting coordinate of obstacle `k`. -/
def oc (useY : Bool) (obs : Array Obstacle) (k : ℕ) : ℚ :=
  pick useY ((obs.getD k default).x, (obs.getD k default).y)

/-- Sorted neighbours give sorted pairs. -/
theorem oc_mono {useY : Bool} {obs : Array Obstacle}
    (h : ∀ k ∈ List.range obs.size, k + 1 < obs.size → oc useY obs k ≤ oc useY obs (k + 1)) :
    ∀ d j, j + d < obs.size → oc useY obs j ≤ oc useY obs (j + d) := by
  intro d
  induction d with
  | zero => intro j _; exact le_rfl
  | succ d ih =>
    intro j hj
    have h1 := ih j (by omega)
    have h2 := h (j + d) (List.mem_range.2 (by omega)) (by omega)
    rw [show j + (d + 1) = j + d + 1 by omega]
    exact h1.trans h2

/-- An obstacle at least `L + ρ` away along the sorting axis passes the first test. -/
theorem far_of_pick {s : Swing} {d : Vec} {ρ : ℚ} {useY : Bool} (h0 : 0 ≤ s.L + ρ)
    (h : s.L + ρ ≤ |pick useY d|) : avoid s #[] d ρ none = true := by
  simp only [avoid, decide_eq_true_eq]
  have : (s.L + ρ) ^ 2 ≤ |pick useY d| ^ 2 := pow_le_pow_left₀ h0 h 2
  rw [sq_abs] at this
  unfold pick at this
  unfold len2 dot
  cases useY
  · simp only [Bool.false_eq_true, ite_false] at this; nlinarith [sq_nonneg d.2]
  · simp only [ite_true] at this; nlinarith [sq_nonneg d.1]

/-- **What the checker computes**, as plain loops. The obstacles are sorted along one axis
(`y` when `useY`, else `x`) with radii
between 0 and `rmax`. For bolt `i`: the length and half-width are not negative, the swing turns
counterclockwise by at most half a turn, its walls are good, and the obstacles from `lo i` to
`hi i` (not included) pass the test with their witness; the obstacle just before `lo i` and the
one at `hi i` are beyond reach along that axis. -/
def checkB {n : ℕ} (sw : Fin n → Swing) (obs : Array Obstacle) (useY : Bool) (rmax : ℚ)
    (lo hi : Fin n → ℕ) (walls : Fin n → Array Wall) (wit : Fin n → ℕ → Witness) : Bool :=
  (List.range obs.size).all (fun k => !decide (k + 1 < obs.size) ||
      decide (oc useY obs k ≤ oc useY obs (k + 1))) &&
    obs.toList.all (fun o => decide (0 ≤ o.r) && decide (o.r ≤ rmax)) &&
    (List.finRange n).all fun i =>
      let s := sw i
      let reach := s.L + s.w + rmax
      let sx := pick useY (s.x, s.y)
      decide (0 ≤ s.L) && decide (0 ≤ s.w) && decide (0 ≤ cross s.a s.e) &&
        (walls i).toList.all (wallOk s) && decide (lo i ≤ hi i) && decide (hi i ≤ obs.size) &&
        (decide (lo i = 0) || decide (oc useY obs (lo i - 1) + reach ≤ sx)) &&
        (decide (hi i = obs.size) || decide (sx + reach ≤ oc useY obs (hi i))) &&
        (List.range' (lo i) (hi i - lo i)).all fun k =>
          let o := obs.getD k default
          avoid s (walls i) (rel s o) (o.r + s.w) (wit i k)

/-- **When the checker says yes, every spanner can swing without touching any obstacle.** -/
theorem clear_of_checkB {n : ℕ} {sw : Fin n → Swing} {obs : Array Obstacle} {rmax : ℚ}
    {useY : Bool} {lo hi : Fin n → ℕ} {walls : Fin n → Array Wall} {wit : Fin n → ℕ → Witness}
    (h : checkB sw obs useY rmax lo hi walls wit = true) : Clear sw obs := by
  simp only [checkB, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, List.mem_finRange,
    true_implies] at h
  obtain ⟨⟨hsort, hr⟩, hsite⟩ := h
  have hsort' : ∀ k ∈ List.range obs.size, k + 1 < obs.size →
      oc useY obs k ≤ oc useY obs (k + 1) := by
    intro k hk hk1
    rcases hsort k (List.mem_range.1 hk) with h1 | h1
    · exact absurd hk1 h1
    · exact h1
  intro i o ho p hp
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hL, hw⟩, hx⟩, hwall⟩, hlohi⟩, hhi⟩, hloW⟩, hhiW⟩, hwin⟩ := hsite i
  have hw' : ∀ c ∈ (walls i).toList, wallOk (sw i) c = true := hwall
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 ho
  rw [Array.length_toList] at hk
  have hget : (obs.toList[k]'(by rw [Array.length_toList]; exact hk)) = obs.getD k default := by
    simp [Array.getD, hk]
  rw [hget]
  set o := obs.getD k default
  have hor := hr o (by rw [← hget]; exact List.getElem_mem _)
  have hρ : 0 ≤ o.r + (sw i).w := by linarith [hor.1]
  -- obstacles out of the window are beyond reach
  have hpk : pick useY (rel (sw i) o) = oc useY obs k - pick useY ((sw i).x, (sw i).y) := by
    cases useY <;> rfl
  have hfar : ∀ (hb : (sw i).L + (o.r + (sw i).w) ≤ |pick useY (rel (sw i) o)|),
      (o.r + (sw i).w) ^ 2 ≤ len2 (p.1 - (rel (sw i) o).1, p.2 - (rel (sw i) o).2) :=
    fun hb => avoid_sound (walls := #[]) hL hρ hx (by simp) (far_of_pick (by linarith) hb) hp
  by_cases h1 : k < lo i
  · rcases hloW with h0 | hb
    · omega
    · have hm := oc_mono hsort' (lo i - 1 - k) k (by omega)
      rw [show k + (lo i - 1 - k) = lo i - 1 by omega] at hm
      apply hfar
      have : (sw i).L + (o.r + (sw i).w) ≤ -pick useY (rel (sw i) o) := by
        rw [hpk]; linarith [hor.2]
      exact this.trans (neg_le_abs _)
  · by_cases h2 : hi i ≤ k
    · rcases hhiW with h0 | hb
      · omega
      · have hm := oc_mono hsort' (k - hi i) (hi i) (by omega)
        rw [show hi i + (k - hi i) = k by omega] at hm
        apply hfar
        have : (sw i).L + (o.r + (sw i).w) ≤ pick useY (rel (sw i) o) := by
          rw [hpk]; linarith [hor.2]
        exact this.trans (le_abs_self _)
    · exact avoid_sound hL hρ hx hw' (hwin k (List.mem_range'_1.2 ⟨by omega, by omega⟩)) hp

end Englib.SpannerSwing
