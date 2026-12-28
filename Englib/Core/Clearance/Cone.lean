/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Clearance.Cone.Defs
public import Englib.Core.Clearance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# A piece of a circular arc lies in its quad

The points `c + α u + β v` (`α, β ≥ 0`) at a distance between `rlo` and `rhi` from `c` lie in the
trapezoid `coneQuad`. The proof uses squares only: `|t|² ≤ rhi²` and `|t|² ≥ rlo²` for
`t = α u + β v`, with the Cauchy–Schwarz inequality for `m = u + v`, and the triangle inequality
`|α u + β v| ≤ α hu + β hv` for whole numbers `hu ≥ |u|`, `hv ≥ |v|`. Cutting a cone in two
(`u, u + v` and `u + v, v`) covers the same points.

## Main results

* `coneQuad_sound`: the points of a piece lie in its quad.
* `coneAll_sound`: if every piece, cut as needed, passes a test that implies a property of the
  points of its quad, then every point of the cone has the property.

## Summary

- Contents: a piece of an annular sector (a cone between two directions, between two radii) held in
  a quad with whole-number corners, and cut in halves where the test fails
- Results: **every point of the piece lies in the quad**: a circular arc can be checked by quads,
  without angles or square roots

## Field

ANZSRC 2020 `401408`
-/

@[expose] public section

namespace Englib.Core.Clearance

/-- The points of the real plane of the piece: `(x, y) = c + α u + β v` with `α, β ≥ 0`, between the
radii `rlo` and `rhi` of `c`. -/
def ConePoint (c : Pt) (rlo rhi : Int) (u v : Pt) (x y : ℝ) : Prop :=
  ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ x - c.x = α * u.x + β * v.x ∧ y - c.y = α * u.y + β * v.y ∧
    (rlo : ℝ) ^ 2 ≤ (x - c.x) ^ 2 + (y - c.y) ^ 2 ∧
    (x - c.x) ^ 2 + (y - c.y) ^ 2 ≤ (rhi : ℝ) ^ 2

/-- **The heart of the proof, over the real numbers.** With `um = u·m`, `vm = v·m`, `m = u + v`:
a point `t = α u + β v` with `rlo ≤ |t| ≤ rhi` lies in the hull of the four points
`u L / um`, `u H / um`, `v H / vm`, `v L / vm`, with `H = rhi hm`. -/
lemma cone_hull_real {ux uy vx vy α β L rlo rhi hu hv hm : ℝ}
    (hum : 0 < ux * (ux + vx) + uy * (uy + vy)) (hvm : 0 < vx * (ux + vx) + vy * (uy + vy))
    (hhu : 0 < hu) (hhv : 0 < hv) (hhm : 0 ≤ hm)
    (huu : ux ^ 2 + uy ^ 2 ≤ hu ^ 2) (hvv : vx ^ 2 + vy ^ 2 ≤ hv ^ 2)
    (hmm : (ux + vx) ^ 2 + (uy + vy) ^ 2 ≤ hm ^ 2) (hL0 : 0 ≤ L)
    (hL1 : L * hu ≤ rlo * (ux * (ux + vx) + uy * (uy + vy)))
    (hL2 : L * hv ≤ rlo * (vx * (ux + vx) + vy * (uy + vy)))
    (hrlo : 0 ≤ rlo) (hrhi : 0 ≤ rhi) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hlo : rlo ^ 2 ≤ (α * ux + β * vx) ^ 2 + (α * uy + β * vy) ^ 2)
    (hhi : (α * ux + β * vx) ^ 2 + (α * uy + β * vy) ^ 2 ≤ rhi ^ 2) :
    ∃ w0 w1 w2 w3 : ℝ, 0 ≤ w0 ∧ 0 ≤ w1 ∧ 0 ≤ w2 ∧ 0 ≤ w3 ∧ w0 + w1 + w2 + w3 = 1 ∧
      (α * ux + β * vx) * ((ux * (ux + vx) + uy * (uy + vy)) * (vx * (ux + vx) + vy * (uy + vy))) =
        w0 * (ux * L * (vx * (ux + vx) + vy * (uy + vy))) +
        w1 * (ux * (rhi * hm) * (vx * (ux + vx) + vy * (uy + vy))) +
        w2 * (vx * (rhi * hm) * (ux * (ux + vx) + uy * (uy + vy))) +
        w3 * (vx * L * (ux * (ux + vx) + uy * (uy + vy))) ∧
      (α * uy + β * vy) * ((ux * (ux + vx) + uy * (uy + vy)) * (vx * (ux + vx) + vy * (uy + vy))) =
        w0 * (uy * L * (vx * (ux + vx) + vy * (uy + vy))) +
        w1 * (uy * (rhi * hm) * (vx * (ux + vx) + vy * (uy + vy))) +
        w2 * (vy * (rhi * hm) * (ux * (ux + vx) + uy * (uy + vy))) +
        w3 * (vy * L * (ux * (ux + vx) + uy * (uy + vy))) := by
  set um := ux * (ux + vx) + uy * (uy + vy) with hum_def
  set vm := vx * (ux + vx) + vy * (uy + vy) with hvm_def
  set tx := α * ux + β * vx with htx
  set ty := α * uy + β * vy with hty
  set H := rhi * hm with hH
  have hs : α * um + β * vm = tx * (ux + vx) + ty * (uy + vy) := by
    rw [htx, hty, hum_def, hvm_def]; ring
  -- the upper bound: the projection on `m` is at most `rhi * hm`
  have hA : α * um + β * vm ≤ H := by
    rw [hs]
    have cs : (tx * (ux + vx) + ty * (uy + vy)) ^ 2 ≤
        (tx ^ 2 + ty ^ 2) * ((ux + vx) ^ 2 + (uy + vy) ^ 2) := by
      calc (tx * (ux + vx) + ty * (uy + vy)) ^ 2
          = (tx ^ 2 + ty ^ 2) * ((ux + vx) ^ 2 + (uy + vy) ^ 2) -
              (tx * (uy + vy) - ty * (ux + vx)) ^ 2 := by ring
        _ ≤ _ := sub_le_self _ (sq_nonneg _)
    have h2 : (tx * (ux + vx) + ty * (uy + vy)) ^ 2 ≤ H ^ 2 := by
      calc (tx * (ux + vx) + ty * (uy + vy)) ^ 2
          ≤ (tx ^ 2 + ty ^ 2) * ((ux + vx) ^ 2 + (uy + vy) ^ 2) := cs
        _ ≤ rhi ^ 2 * hm ^ 2 := mul_le_mul hhi hmm (by positivity) (sq_nonneg _)
        _ = H ^ 2 := by rw [hH]; ring
    exact (abs_le_of_sq_le_sq' h2 (mul_nonneg hrhi hhm)).2
  -- the triangle inequality, with whole bounds of the lengths
  have huv : ux * vx + uy * vy ≤ hu * hv := by
    have h1 : (ux * vx + uy * vy) ^ 2 ≤ (hu * hv) ^ 2 := by
      calc (ux * vx + uy * vy) ^ 2
          = (ux ^ 2 + uy ^ 2) * (vx ^ 2 + vy ^ 2) - (ux * vy - uy * vx) ^ 2 := by ring
        _ ≤ (ux ^ 2 + uy ^ 2) * (vx ^ 2 + vy ^ 2) := sub_le_self _ (sq_nonneg _)
        _ ≤ hu ^ 2 * hv ^ 2 := mul_le_mul huu hvv (by positivity) (sq_nonneg _)
        _ = (hu * hv) ^ 2 := by ring
    exact (abs_le_of_sq_le_sq' h1 (by positivity)).2
  have hstar : rlo ≤ α * hu + β * hv := by
    have h2 : tx ^ 2 + ty ^ 2 ≤ (α * hu + β * hv) ^ 2 := by
      have e1 := mul_le_mul_of_nonneg_left huu (sq_nonneg α)
      have e2 := mul_le_mul_of_nonneg_left hvv (sq_nonneg β)
      have e3 := mul_le_mul_of_nonneg_left huv (mul_nonneg hα hβ)
      rw [htx, hty]
      nlinarith [e1, e2, e3]
    exact (abs_le_of_sq_le_sq' (le_trans hlo h2) (by positivity)).2
  -- the lower bound
  have hB : L ≤ α * um + β * vm := by
    by_cases hL : L = 0
    · rw [hL]; positivity
    · have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hL)
      have hrpos : 0 < rlo := by
        by_contra hr
        have : rlo = 0 := le_antisymm (not_lt.1 hr) hrlo
        rw [this] at hL1
        have : 0 < L * hu := mul_pos hLpos hhu
        linarith
      have e1 : α * (L * hu) ≤ α * (rlo * um) := mul_le_mul_of_nonneg_left hL1 hα
      have e2 : β * (L * hv) ≤ β * (rlo * vm) := mul_le_mul_of_nonneg_left hL2 hβ
      have e3 : L * rlo ≤ L * (α * hu + β * hv) := mul_le_mul_of_nonneg_left hstar hL0
      have : rlo * L ≤ rlo * (α * um + β * vm) := by nlinarith [e1, e2, e3]
      exact le_of_mul_le_mul_left this hrpos
  -- the weights
  have hs1 : 0 ≤ α * um := mul_nonneg hα hum.le
  have hs2 : 0 ≤ β * vm := mul_nonneg hβ hvm.le
  by_cases hs0 : α * um + β * vm = 0
  · have e1 : α * um = 0 := by linarith
    have e2 : β * vm = 0 := by linarith
    have hL : L = 0 := by linarith
    refine ⟨1, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · rw [hL]
      calc tx * (um * vm) = ux * (α * um) * vm + vx * (β * vm) * um := by rw [htx]; ring
        _ = _ := by rw [e1, e2]; ring
    · rw [hL]
      calc ty * (um * vm) = uy * (α * um) * vm + vy * (β * vm) * um := by rw [hty]; ring
        _ = _ := by rw [e1, e2]; ring
  · have hspos : 0 < α * um + β * vm := lt_of_le_of_ne (add_nonneg hs1 hs2) (Ne.symm hs0)
    set s := α * um + β * vm with hsdef
    obtain ⟨θ, hθ0, hθ1, hθ⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ θ * (H - L) = s - L := by
      by_cases hHL : 0 < H - L
      · refine ⟨(s - L) / (H - L), div_nonneg (by linarith) hHL.le, ?_, ?_⟩
        · rw [div_le_one hHL]; linarith
        · field_simp
      · refine ⟨0, le_refl _, by norm_num, ?_⟩
        have : H = L := by linarith
        have : s = L := by linarith
        linarith
    set p := (α * um) / s with hp
    have hps : p * s = α * um := by rw [hp]; field_simp
    have hp0 : 0 ≤ p := div_nonneg hs1 hspos.le
    have hp1 : p ≤ 1 := by rw [hp, div_le_one hspos]; linarith
    have hK : L + θ * (H - L) = s := by linarith
    have hβs : (1 - p) * s = β * vm := by
      have h1 : (1 - p) * s = s - p * s := by ring
      rw [h1, hps]; linarith
    refine ⟨(1 - θ) * p, θ * p, θ * (1 - p), (1 - θ) * (1 - p), mul_nonneg (by linarith) hp0,
      mul_nonneg hθ0 hp0, mul_nonneg hθ0 (by linarith), mul_nonneg (by linarith) (by linarith),
      by ring, ?_, ?_⟩
    · have e : (1 - θ) * p * (ux * L * vm) + θ * p * (ux * H * vm) + θ * (1 - p) * (vx * H * um) +
          (1 - θ) * (1 - p) * (vx * L * um) =
          (ux * vm * p + vx * um * (1 - p)) * (L + θ * (H - L)) := by ring
      rw [e, hK]
      calc tx * (um * vm) = ux * (α * um) * vm + vx * (β * vm) * um := by rw [htx]; ring
        _ = ux * (p * s) * vm + vx * ((1 - p) * s) * um := by rw [hps, hβs]
        _ = (ux * vm * p + vx * um * (1 - p)) * s := by ring
    · have e : (1 - θ) * p * (uy * L * vm) + θ * p * (uy * H * vm) + θ * (1 - p) * (vy * H * um) +
          (1 - θ) * (1 - p) * (vy * L * um) =
          (uy * vm * p + vy * um * (1 - p)) * (L + θ * (H - L)) := by ring
      rw [e, hK]
      calc ty * (um * vm) = uy * (α * um) * vm + vy * (β * vm) * um := by rw [hty]; ring
        _ = uy * (p * s) * vm + vy * ((1 - p) * s) * um := by rw [hps, hβs]
        _ = (uy * vm * p + vy * um * (1 - p)) * s := by ring

/-- The points of a piece lie in the quad of `coneQuadOf`, for whole numbers that satisfy the
conditions of the heart of the proof. -/
theorem coneQuadOf_sound {c u v : Pt} {rlo rhi hu hv hm L : Int}
    (hum : 0 < u.x * (u.x + v.x) + u.y * (u.y + v.y))
    (hvm : 0 < v.x * (u.x + v.x) + v.y * (u.y + v.y)) (hhu : 0 < hu) (hhv : 0 < hv)
    (hhm : 0 ≤ hm) (huu : u.x * u.x + u.y * u.y ≤ hu * hu)
    (hvv : v.x * v.x + v.y * v.y ≤ hv * hv)
    (hmm : (u.x + v.x) * (u.x + v.x) + (u.y + v.y) * (u.y + v.y) ≤ hm * hm) (hL0 : 0 ≤ L)
    (hL1 : L * hu ≤ rlo * (u.x * (u.x + v.x) + u.y * (u.y + v.y)))
    (hL2 : L * hv ≤ rlo * (v.x * (u.x + v.x) + v.y * (u.y + v.y))) (hrlo : 0 ≤ rlo)
    (hrhi : 0 ≤ rhi) {x y : ℝ} (h : ConePoint c rlo rhi u v x y) :
    0 < (coneQuadOf c u v L (rhi * hm)).d ∧ InQuad (coneQuadOf c u v L (rhi * hm)) x y := by
  obtain ⟨α, β, hα, hβ, hx, hy, hlo, hhi⟩ := h
  refine ⟨mul_pos hum hvm, ?_⟩
  have hx' : x - c.x = α * u.x + β * v.x := hx
  have hy' : y - c.y = α * u.y + β * v.y := hy
  rw [hx'] at hlo hhi
  rw [hy'] at hlo hhi
  obtain ⟨w0, w1, w2, w3, h0, h1, h2, h3, hs, ex, ey⟩ := cone_hull_real
    (ux := u.x) (uy := u.y) (vx := v.x) (vy := v.y) (α := α) (β := β) (L := L) (rlo := rlo)
    (rhi := rhi) (hu := hu) (hv := hv) (hm := hm)
    (by exact_mod_cast hum) (by exact_mod_cast hvm) (by exact_mod_cast hhu)
    (by exact_mod_cast hhv) (by exact_mod_cast hhm)
    (by have h : (u.x : ℝ) * u.x + (u.y : ℝ) * u.y ≤ (hu : ℝ) * hu := by exact_mod_cast huu
        nlinarith [h])
    (by have h : (v.x : ℝ) * v.x + (v.y : ℝ) * v.y ≤ (hv : ℝ) * hv := by exact_mod_cast hvv
        nlinarith [h])
    (by have h : ((u.x : ℝ) + v.x) * (u.x + v.x) + ((u.y : ℝ) + v.y) * (u.y + v.y) ≤
          (hm : ℝ) * hm := by exact_mod_cast hmm
        nlinarith [h])
    (by exact_mod_cast hL0) (by exact_mod_cast hL1) (by exact_mod_cast hL2)
    (by exact_mod_cast hrlo) (by exact_mod_cast hrhi) hα hβ hlo hhi
  refine ⟨w0, w1, w2, w3, h0, h1, h2, h3, hs, ?_, ?_⟩
  · simp only [coneQuadOf]
    push_cast
    have : x = c.x + (α * u.x + β * v.x) := by linarith
    rw [this]
    linear_combination ex - ((c.x : ℝ) * ((u.x * (u.x + v.x) + u.y * (u.y + v.y)) *
      (v.x * (u.x + v.x) + v.y * (u.y + v.y)))) * hs
  · simp only [coneQuadOf]
    push_cast
    have : y = c.y + (α * u.y + β * v.y) := by linarith
    rw [this]
    linear_combination ey - ((c.y : ℝ) * ((u.x * (u.x + v.x) + u.y * (u.y + v.y)) *
      (v.x * (u.x + v.x) + v.y * (u.y + v.y)))) * hs

/-- **The points of a piece lie in its quad.** If `coneQuad` gives a quad, its denominator is
positive and every point `c + α u + β v` (`α, β ≥ 0`) at a distance from `c` between `rlo` and
`rhi` is in it. -/
theorem coneQuad_sound {c : Pt} {rlo rhi : Int} {u v : Pt} {q : Quad}
    (h : coneQuad c rlo rhi u v = some q) {x y : ℝ} (hp : ConePoint c rlo rhi u v x y) :
    0 < q.d ∧ InQuad q x y := by
  unfold coneQuad at h
  simp only [] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hum, hvm⟩, hhu⟩, hhv⟩, hhm⟩, huu⟩, hvv⟩, hmm⟩, hrlo⟩, hrr⟩ := hc
    have hq := (Option.some.inj h).symm
    subst hq
    refine coneQuadOf_sound hum hvm hhu hhv hhm huu hvv hmm ?_ ?_ ?_ hrlo (le_trans hrlo hrr) hp
    · exact le_min (Int.ediv_nonneg (mul_nonneg hrlo hum.le) hhu.le)
        (Int.ediv_nonneg (mul_nonneg hrlo hvm.le) hhv.le)
    · calc min (rlo * (u.x * (u.x + v.x) + u.y * (u.y + v.y)) / _)
            (rlo * (v.x * (u.x + v.x) + v.y * (u.y + v.y)) / _) * _
          ≤ (rlo * (u.x * (u.x + v.x) + u.y * (u.y + v.y)) / _) * _ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hhu.le
        _ ≤ _ := Int.ediv_mul_le _ hhu.ne'
    · calc min (rlo * (u.x * (u.x + v.x) + u.y * (u.y + v.y)) / _)
            (rlo * (v.x * (u.x + v.x) + v.y * (u.y + v.y)) / _) * _
          ≤ (rlo * (v.x * (u.x + v.x) + v.y * (u.y + v.y)) / _) * _ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hhv.le
        _ ≤ _ := Int.ediv_mul_le _ hhv.ne'
  · exact absurd h (by simp)

/-- A point of the cone between `u` and `v` is in one of the two cones between `u` and `u + v`, and
between `u + v` and `v`. -/
lemma ConePoint.cut {c : Pt} {rlo rhi : Int} {u v : Pt} {x y : ℝ}
    (h : ConePoint c rlo rhi u v x y) :
    ConePoint c rlo rhi u ⟨u.x + v.x, u.y + v.y⟩ x y ∨
      ConePoint c rlo rhi ⟨u.x + v.x, u.y + v.y⟩ v x y := by
  obtain ⟨α, β, hα, hβ, hx, hy, hlo, hhi⟩ := h
  rcases le_total β α with hab | hab
  · left
    refine ⟨α - β, β, by linarith, hβ, ?_, ?_, hlo, hhi⟩
    · push_cast; linarith
    · push_cast; linarith
  · right
    refine ⟨α, β - α, hα, by linarith, ?_, ?_, hlo, hhi⟩
    · push_cast; linarith
    · push_cast; linarith

/-- **Every point of the cone has the property, if every piece, cut as needed, passes the test.**
`good` is what holds of the points of a quad that passes `ok`. -/
theorem coneAll_sound {ok : Quad → Bool} {good : ℝ → ℝ → Prop}
    (hok : ∀ q, ok q = true → 0 < q.d → ∀ x y, InQuad q x y → good x y) {c : Pt}
    {rlo rhi : Int} : ∀ (n : Nat) (u v : Pt), coneAll ok c rlo rhi n u v = true →
      ∀ x y, ConePoint c rlo rhi u v x y → good x y := by
  intro n
  induction n with
  | zero =>
    intro u v h x y hp
    simp only [coneAll] at h
    cases hq : coneQuad c rlo rhi u v with
    | none => simp [hq] at h
    | some q =>
      rw [hq] at h
      have hsound := coneQuad_sound hq hp
      exact hok q (by simpa using h) hsound.1 x y hsound.2
  | succ n ih =>
    intro u v h x y hp
    simp only [coneAll, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · cases hq : coneQuad c rlo rhi u v with
      | none => simp [hq] at h
      | some q =>
        rw [hq] at h
        have hsound := coneQuad_sound hq hp
        exact hok q (by simpa using h) hsound.1 x y hsound.2
    · rcases hp.cut with hc | hc
      · exact ih _ _ h.1 x y hc
      · exact ih _ _ h.2 x y hc

end Englib.Core.Clearance
