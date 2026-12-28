/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Mechanical.Linkage.Force
public import Englib.Mechanical.Linkage.Path.Defs

/-!
# Wanted paths and extreme positions of a mechanism

The curve that a point of the coupler draws is what many mechanisms are made for: a nearly straight
line, or a place for each angle of the crank. This module proves that a point stays within a
distance of a wanted path at every angle, and that a quantity passes a bound within a range of crank
angles only. Both tests follow the motion of `Englib.Mechanical.Linkage` over whole parts of the
turn.

## Main definitions

* `Linkage.Path.Says`: what is claimed of a wanted path at one angle.
* `Linkage.InRange`: an angle of the crank lies in a range, whole turns aside.

## Main statements

* `Linkage.gap_spec`: cutting a range until a test passes covers the range.
* `Linkage.Path.exists_part`: a path with an angle at each corner has a place for every angle.
* `Linkage.Path.near_spec`: **the test of a wanted path is right** at every angle of a piece.
* `Linkage.Reach.outside_spec`, `Linkage.Reach.reached_spec`: the bound is reached in the range, and
  not passed outside.

## Tags

coupler curve, path generation, function generation, stroke, dead centre, linkage

## Summary

- Contents: the path of a point of a mechanism, and where a quantity is extreme
- Results: **a point stays within a distance of a wanted path at every angle of the crank**, also
  with a place for each angle; an extreme value is reached within a range of angles

## Field

ANZSRC 2020 `401702`
-/

@[expose] public section

open Set Real

namespace Englib

namespace Linkage

variable {n : ℕ}

/-! ### Cutting a range -/

/-- **Every point of the range lies in a part on which the test passes.** -/
theorem gap_spec {f : ℚ → ℚ → Bool} : ∀ {depth : ℕ} {lo hi : ℚ}, gap f depth lo hi = none →
    ∀ {δ : ℝ}, (lo : ℝ) ≤ δ → δ ≤ hi → ∃ d h : ℚ, f d h = true ∧ |δ - d| ≤ h := by
  have here : ∀ {lo hi : ℚ} {δ : ℝ}, (lo : ℝ) ≤ δ → δ ≤ hi →
      |δ - ((lo + hi) / 2 : ℚ)| ≤ ((hi - lo) / 2 : ℚ) := fun h1 h2 => by
    push_cast; exact abs_le.2 ⟨by linarith, by linarith⟩
  intro depth
  induction depth with
  | zero =>
    intro lo hi h δ h1 h2
    unfold gap at h
    split_ifs at h with hf
    exact ⟨_, _, hf, here h1 h2⟩
  | succ depth ih =>
    intro lo hi h δ h1 h2
    unfold gap at h
    split_ifs at h with hf
    · exact ⟨_, _, hf, here h1 h2⟩
    · dsimp only at h
      split at h
      · exact absurd h (by simp)
      · next h' =>
        rcases le_total δ (((lo + hi) / 2 : ℚ) : ℝ) with h3 | h3
        · exact ih h' h1 h3
        · exact ih h h3 h2

/-- `rangeP`: a number near a polynomial lies between its bounds. -/
lemma rangeP_spec {h e : ℚ} {p : Poly1} {δ x : ℝ} (hδ : |δ| ≤ h) (hx : |x - evalR δ p| ≤ e) :
    ((rangeP h p e).1 : ℝ) ≤ x ∧ x ≤ ((rangeP h p e).2 : ℝ) := by
  have key : |evalR δ p - ((p.getD 0 0 : ℚ) : ℝ)| ≤ h * bnd h (p.drop 1) := by
    cases p with
    | nil => simp [evalR, bnd]
    | cons a q =>
      have h1 := abs_evalR_le hδ q
      have e1 : evalR δ (a :: q) - (((a :: q).getD 0 0 : ℚ) : ℝ) = δ * evalR δ q := by
        simp [evalR]
      rw [e1, abs_mul]
      exact mul_le_mul hδ (by simpa using h1) (abs_nonneg _) ((abs_nonneg _).trans hδ)
  have h1 := abs_le.1 key
  have h2 := abs_le.1 hx
  simp only [rangeP]
  push_cast
  exact ⟨by linarith, by linarith⟩

/-- The angle `θ` (radians) lies in the range from `a` to `b` degrees, whole turns aside. -/
def InRange (a b : ℚ) (θ : ℝ) : Prop :=
  ∃ z : ℤ, (a : ℝ) ≤ θ * 180 / π - 360 * z ∧ θ * 180 / π - 360 * z ≤ b

/-- Which whole turns matter, for angles of one turn that starts within `[−1°, 360°)`. -/
lemma mem_turns {φ : ℝ} (h0 : -1 ≤ φ) (h1 : φ < 720) {a b : ℚ} (ha : 0 ≤ a) (hb : b ≤ 720) {z : ℤ}
    (h2 : (a : ℝ) ≤ φ - 360 * z) (h3 : φ - 360 * z ≤ b) : z ∈ turns := by
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (b : ℝ) ≤ 720 := by exact_mod_cast hb
  have h4 : (z : ℝ) < 2 := by linarith
  have h5 : (-3 : ℝ) < z := by linarith
  have h4' : z < 2 := by exact_mod_cast h4
  have h5' : -3 < z := by exact_mod_cast h5
  simp only [turns, List.mem_cons, List.not_mem_nil, or_false]
  omega

section Part

variable {S : System n} {p : Piece n} {k : ℕ} {θ : ℝ} {d h : ℚ}

/-- The angle of the crank in degrees, on a part of a piece. -/
lemma angleOn_near (hg : p.Good S) (hk : Fits p k) (hθ : θ ∈ Icc (p.first k) (p.last k)) :
    |θ * 180 / π - evalR (p.off k θ - d) (p.angleOn k d)| ≤ p.angleError := by
  have h1 := angle_near hg hk hθ
  rw [Piece.angleOn, evalR_addP, evalR_shiftP (d : ℝ) _ rfl]
  have e : (d : ℝ) + (p.off k θ - d) = p.off k θ := by ring
  rw [e]
  simp only [evalR, mul_zero, add_zero]
  push_cast
  rw [← sub_sub]
  exact h1

/-- A quantity on a part of a piece, near a shifted polynomial. -/
lemma shift_near {x : ℝ} {q : Poly1} {e : ℚ} {δ : ℝ} (hx : |x - evalR δ q| ≤ e) :
    |x - evalR (δ - d) (shiftP d q)| ≤ e := by
  rw [evalR_shiftP (d : ℝ) _ rfl]
  have e : (d : ℝ) + (δ - d) = δ := by ring
  rwa [e]

end Part

/-! ### Wanted paths -/

/-- The point `(x, y)` lies within `tol` of the place `A + s (B − A)`. -/
def Within (tol : ℚ) (A B : Corner) (s x y : ℝ) : Prop :=
  (x - (A.x + s * (B.x - A.x))) ^ 2 + (y - (A.y + s * (B.y - A.y))) ^ 2 ≤ (tol : ℝ) ^ 2

/-- **What is claimed of a wanted path** at the crank angle `θ`, with the joints at `x`. When the
angle, whole turns aside, is one for which the path is asked: the point lies within `tol` of some
place on the path; or, for a path with an angle at each corner, within `tol` of the place that
belongs to this angle, which goes evenly from each corner to the next. -/
def Path.Says (W : Path n) (θ : ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ z : ℤ, (W.a : ℝ) ≤ θ * 180 / π - 360 * z → θ * 180 / π - 360 * z ≤ W.b →
    if W.timed then ∀ c ∈ W.parts, (c.1.φ : ℝ) ≤ θ * 180 / π - 360 * z →
        θ * 180 / π - 360 * z ≤ c.2.φ →
          Within W.tol c.1 c.2 ((θ * 180 / π - 360 * z - c.1.φ) / (c.2.φ - c.1.φ))
            (W.x.eval (cos θ) (sin θ) x) (W.y.eval (cos θ) (sin θ) x)
    else ∃ c ∈ W.parts, ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ Within W.tol c.1 c.2 s
        (W.x.eval (cos θ) (sin θ) x) (W.y.eval (cos θ) (sin θ) x)

/-- **A path with an angle at each corner has a place for every angle asked.** -/
theorem Path.exists_part {W : Path n} (h : W.ok = true) (ht : W.timed = true) {φ : ℝ}
    (h1 : (W.a : ℝ) ≤ φ) (h2 : φ ≤ W.b) : ∃ c ∈ W.parts, (c.1.φ : ℝ) ≤ φ ∧ φ ≤ c.2.φ := by
  simp only [Path.ok, ht, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, hl⟩, -⟩, ha, hb⟩ := h
  have key : ∀ (l : List (Corner × Corner)), Path.linked l = true →
      (∃ c, l.head? = some c ∧ (c.1.φ : ℝ) ≤ φ) → (∃ c, l.getLast? = some c ∧ φ ≤ c.2.φ) →
      ∃ c ∈ l, (c.1.φ : ℝ) ≤ φ ∧ φ ≤ c.2.φ := by
    intro l
    induction l with
    | nil => rintro - ⟨c, hc, -⟩; simp at hc
    | cons c l ih =>
      rintro hl ⟨c0, hc0, h3⟩ ⟨c1, hc1, h4⟩
      simp only [List.head?_cons, Option.some.injEq] at hc0
      subst hc0
      cases l with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hc1
        subst hc1
        exact ⟨c, by simp, h3, h4⟩
      | cons c' l =>
        simp only [Path.linked, Bool.and_eq_true, decide_eq_true_eq] at hl
        rcases le_total φ (c.2.φ : ℝ) with h5 | h5
        · exact ⟨c, by simp, h3, h5⟩
        · obtain ⟨e, he, h6⟩ := ih hl.2 ⟨c', rfl, by rw [← hl.1.1]; exact h5⟩
            ⟨c1, by simpa [List.getLast?_cons_cons] using hc1, h4⟩
          exact ⟨e, List.mem_cons_of_mem _ he, h6⟩
  refine key _ hl ?_ ?_
  · cases hh : W.parts.head? with
    | none => simp [hh] at ha
    | some c =>
      simp only [hh, Option.any_some, decide_eq_true_eq] at ha
      exact ⟨c, rfl, by rw [ha]; exact h1⟩
  · cases hh : W.parts.getLast? with
    | none => simp [hh] at hb
    | some c =>
      simp only [hh, Option.any_some, decide_eq_true_eq] at hb
      exact ⟨c, rfl, by rw [hb]; exact h2⟩

/-- `nearPlace`: a vector near the polynomials is no longer than `tol`. -/
lemma nearPlace_spec {h e tol : ℚ} {px py s : Poly1} {A B : Corner}
    (hc : nearPlace h px py e tol A B s = true) {δ : ℝ} (hδ : |δ| ≤ h) {X Y : ℝ}
    (hXY : |X - (evalR δ px - (A.x + evalR δ s * (B.x - A.x)))| +
      |Y - (evalR δ py - (A.y + evalR δ s * (B.y - A.y)))| ≤ e) :
    X ^ 2 + Y ^ 2 ≤ (tol : ℝ) ^ 2 := by
  simp only [nearPlace, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨he, hb⟩ := hc
  have h1 := below_spec hb hδ
  have single : ∀ q : ℚ, evalR δ [q] = q := fun q => by simp [evalR]
  simp only [evalR_addP, evalR_mulP, evalR_smulP, single] at h1
  push_cast at h1
  set U := evalR δ px - (A.x + evalR δ s * (B.x - A.x)) with hU
  set V := evalR δ py - (A.y + evalR δ s * (B.y - A.y)) with hV
  have h2 : U ^ 2 + V ^ 2 ≤ ((tol : ℝ) - e) ^ 2 := by
    refine le_trans (le_of_eq ?_) h1
    rw [hU, hV]; ring
  have he' : (0 : ℝ) ≤ tol - e := by
    have : (e : ℝ) ≤ tol := by exact_mod_cast he
    linarith
  have hU1 : |U| ≤ tol - e := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg V]) he'
  have hV1 : |V| ≤ tol - e := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg U]) he'
  set P := X - U with hP
  set Q := Y - V with hQ
  have h3 : U * P ≤ (tol - e) * |P| := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hU1 (abs_nonneg _))
  have h4 : V * Q ≤ (tol - e) * |Q| := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hV1 (abs_nonneg _))
  have h5 : P ^ 2 + Q ^ 2 ≤ (|P| + |Q|) ^ 2 := by
    rw [← sq_abs P, ← sq_abs Q]
    nlinarith [mul_nonneg (abs_nonneg P) (abs_nonneg Q)]
  have h0 : 0 ≤ |P| + |Q| := by positivity
  have e1 : X ^ 2 + Y ^ 2 = U ^ 2 + V ^ 2 + 2 * (U * P + V * Q) + (P ^ 2 + Q ^ 2) := by
    rw [hP, hQ]; ring
  have h6 : (tol - e) * |P| + (tol - e) * |Q| ≤ (tol - e : ℝ) * e := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hXY he'
  have h7 : (|P| + |Q|) ^ 2 ≤ (e : ℝ) ^ 2 := pow_le_pow_left₀ h0 hXY 2
  rw [e1]
  nlinarith

/-- **The test of a wanted path is right**: when it passes on a part of a piece, the point is where
it is wanted at every angle of the part. -/
theorem Path.near_spec {W : Path n} {S : System n} {p : Piece n} {k : ℕ} {e d h : ℚ} {θ : ℝ}
    {x : Fin n → ℝ} (hok : W.ok = true) (hc : W.near p k e d h = true) (hg : p.Good S)
    (hk : Fits p k) (hθ : θ ∈ Icc (p.first k) (p.last k)) (h0 : -1 ≤ θ * 180 / π)
    (h1 : θ * 180 / π < 720) (hδ : |p.off k θ - d| ≤ h)
    (hx : |W.x.eval (cos θ) (sin θ) x - evalR (p.off k θ) (p.form W.x)| +
      |W.y.eval (cos θ) (sin θ) x - evalR (p.off k θ) (p.form W.y)| ≤ e) : W.Says θ x := by
  intro z hz1 hz2
  simp only [Path.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨-, -, ha, -, hb⟩, -⟩ := hok
  have hzt := mem_turns h0 h1 ha hb hz1 hz2
  simp only [Path.near, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    at hc
  obtain ⟨-, hc⟩ := hc
  have hφ := angleOn_near (d := d) hg hk hθ
  have hr := rangeP_spec hδ hφ
  set r := rangeP h (p.angleOn k d) p.angleError
  set φ := θ * 180 / π with hφd
  have out1 : ∀ q : ℚ, r.2 - 360 * z < q → φ - 360 * z < q := fun q hq => by
    have : ((r.2 - 360 * z : ℚ) : ℝ) < q := by exact_mod_cast hq
    push_cast at this; linarith
  have out2 : ∀ q : ℚ, q < r.1 - 360 * z → (q : ℝ) < φ - 360 * z := fun q hq => by
    have : (q : ℝ) < ((r.1 - 360 * z : ℚ) : ℝ) := by exact_mod_cast hq
    push_cast at this; linarith
  have ex : ∀ q : Poly1, evalR (p.off k θ - d) (shiftP d q) = evalR (p.off k θ) q := fun q => by
    rw [evalR_shiftP (d : ℝ) _ rfl]; congr 1; ring
  rcases hc z hzt with (h2 | h2) | h2
  · exact absurd hz1 (not_le.2 (out1 _ h2))
  · exact absurd hz2 (not_le.2 (out2 _ h2))
  · by_cases ht : W.timed = true
    · simp only [ht, ↓reduceIte, List.all_eq_true, Path.partOk, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at h2 ⊢
      intro c hcm hc1 hc2
      rcases h2 c hcm with (h3 | h3) | ⟨h3, h4⟩
      · exact absurd hc1 (not_le.2 (out1 _ h3))
      · exact absurd hc2 (not_le.2 (out2 _ h3))
      · have hlen : (0 : ℝ) < c.2.φ - c.1.φ := by
          have : (c.1.φ : ℝ) < c.2.φ := by exact_mod_cast h3
          linarith
        refine nearPlace_spec h4 hδ ?_
        have es : evalR (p.off k θ - d) (smulP (1 / (c.2.φ - c.1.φ))
            (addP [-360 * z - c.1.φ] (p.angleOn k d))) = (1 / (c.2.φ - c.1.φ)) *
              (evalR (p.off k θ - d) (p.angleOn k d) - 360 * z - c.1.φ) := by
          rw [evalR_smulP, evalR_addP]
          simp only [evalR, mul_zero, add_zero]
          push_cast
          ring
        set a' := evalR (p.off k θ - d) (p.angleOn k d)
        have hs : |(φ - 360 * z - c.1.φ) / (c.2.φ - c.1.φ) -
            1 / (c.2.φ - c.1.φ) * (a' - 360 * z - c.1.φ)| ≤
              1 / (c.2.φ - c.1.φ) * p.angleError := by
          have e2 : (φ - 360 * z - c.1.φ) / (c.2.φ - c.1.φ) -
              1 / (c.2.φ - c.1.φ) * (a' - 360 * z - c.1.φ) =
                1 / (c.2.φ - c.1.φ : ℝ) * (φ - a') := by ring
          rw [e2, abs_mul, abs_of_pos (one_div_pos.2 hlen)]
          exact mul_le_mul_of_nonneg_left hφ (one_div_pos.2 hlen).le
        rw [ex, ex, es]
        set s := (φ - 360 * z - c.1.φ) / (c.2.φ - c.1.φ)
        set s' := 1 / (c.2.φ - c.1.φ) * (a' - 360 * z - c.1.φ)
        set E := 1 / (c.2.φ - c.1.φ : ℝ) * p.angleError
        have two : ∀ (X P A B : ℝ), |X - (A + s * (B - A)) - (P - (A + s' * (B - A)))| ≤
            |X - P| + |B - A| * E := fun X P A B => by
          have e3 : X - (A + s * (B - A)) - (P - (A + s' * (B - A))) =
              (X - P) - (B - A) * (s - s') := by ring
          rw [e3]
          refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
        refine (add_le_add (two _ _ _ _) (two _ _ _ _)).trans ?_
        push_cast [Rat.abs_eq_abs]
        have e4 : E = 1 / (c.2.φ - c.1.φ : ℝ) * p.angleError := rfl
        rw [← e4]
        nlinarith [hx]
    · simp only [ht, Bool.false_eq_true, ↓reduceIte, Path.someOk] at h2 ⊢
      split at h2
      · simp at h2
      · next A B _ =>
        simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h2
        obtain ⟨⟨⟨c, hcm, e1, e2, e3, e4⟩, h3⟩, h4⟩ := h2
        simp only [onPart, Bool.and_eq_true, decide_eq_true_eq] at h3
        have hs := rangeP_spec (e := 0) hδ (p := footOn h (shiftP d (p.form W.x))
          (shiftP d (p.form W.y)) A B) (by simp :
            |evalR (p.off k θ - d) (footOn h (shiftP d (p.form W.x)) (shiftP d (p.form W.y)) A B) -
              evalR (p.off k θ - d)
                (footOn h (shiftP d (p.form W.x)) (shiftP d (p.form W.y)) A B)| ≤ ((0 : ℚ) : ℝ))
        have l1 : (0 : ℝ) ≤ _ := Rat.cast_nonneg.2 h3.1
        have l2 := Rat.cast_le (K := ℝ).2 h3.2
        push_cast at l2
        refine ⟨c, hcm, _, l1.trans hs.1, hs.2.trans l2, ?_⟩
        rw [Within, e1, e2, e3, e4]
        refine nearPlace_spec h4 hδ ?_
        rw [ex, ex]
        refine le_trans (le_of_eq ?_) hx
        congr 2 <;> ring

/-! ### Extreme values -/

/-- A limit holds on a part of a piece. -/
lemma limitOn_spec {p : Piece n} {e d h : ℚ} {l : Limit n} (hc : p.limitOn e l d h = true) {θ δ : ℝ}
    {x : Fin n → ℝ} (hδ : |δ - d| ≤ h)
    (hx : |l.m.value (cos θ) (sin θ) x - evalR δ (p.meas l.m)| ≤ e) : l.Holds θ x := by
  simp only [Piece.limitOn, Bool.and_eq_true] at hc
  obtain ⟨⟨-, h1⟩, h2⟩ := hc
  have he := abs_le.1 (shift_near (d := d) hx)
  constructor
  · intro lo hlo
    rw [Option.mem_def.1 hlo] at h2
    have := below_spec h2 hδ
    rw [evalR_smulP] at this
    push_cast at this
    linarith [he.1]
  · intro hi hhi
    rw [Option.mem_def.1 hhi] at h1
    have := below_spec h1 hδ
    push_cast at this
    linarith [he.2]

/-- `inside`: the angle lies in the range. -/
lemma Reach.inside_spec {R : Reach n} {S : System n} {p : Piece n} {k : ℕ} {d h : ℚ} {θ : ℝ}
    (hc : R.inside p k d h = true) (hg : p.Good S) (hk : Fits p k)
    (hθ : θ ∈ Icc (p.first k) (p.last k)) (hδ : |p.off k θ - d| ≤ h) : InRange R.a R.b θ := by
  simp only [Reach.inside, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨z, -, h1, h2⟩ := hc
  have hr := rangeP_spec hδ (angleOn_near (d := d) hg hk hθ)
  have h1' := Rat.cast_le (K := ℝ).2 h1
  have h2' := Rat.cast_le (K := ℝ).2 h2
  push_cast at h1' h2'
  exact ⟨z, by linarith, by linarith⟩

/-! ### The motion in each piece -/

/-- Every place of a piece belongs to an angle of the crank. -/
lemma exists_angle {S : System n} {p : Piece n} (hg : p.Good S) {k : ℕ} {d : ℚ} (hd : |d| ≤ p.h) :
    ∃ θ ∈ Icc (p.first k) (p.last k), p.off k θ = d := by
  have := hg
  obtain ⟨h1, h2⟩ := abs_le.1 hd
  have h1' : -(p.h : ℝ) ≤ d := by exact_mod_cast h1
  have h2' : (d : ℝ) ≤ p.h := by exact_mod_cast h2
  refine ⟨angle k (p.t₀ + d), ⟨angle_mono k (by linarith), angle_mono k (by linarith)⟩, ?_⟩
  have e : param k (angle k ((p.t₀ : ℝ) + d)) = p.t₀ + d := by
    rw [param, angle, show (k * π + 2 * arctan ((p.t₀ : ℝ) + d) - k * π) / 2 =
      arctan ((p.t₀ : ℝ) + d) by ring, tan_arctan]
  rw [Piece.off, e]; ring

/-- A continuous motion with closed loops that starts in the tube of the first piece of a chain is
in the thin tube of each piece, at every angle of the piece. -/
theorem chain_in {S : System n} {Ls : List (Limit n)} {X v : ℝ → Fin n → ℝ} (hv : S.Real v) :
    ∀ {qs : List (Piece n)} {p : Piece n} {k : ℕ}, Fits p k → chainOk S Ls p qs = true →
      ContinuousOn X (Icc (p.first k) (chainEnd k p qs)) →
      (∀ θ ∈ Icc (p.first k) (chainEnd k p qs), S.ClosesAt v θ (X θ)) →
      Tube.Near p.wR (p.centre (-(p.h : ℝ))) p.R (X (p.first k)) →
      ∀ e ∈ indexed k p qs, Fits e.2 e.1 ∧ e.2.Good S ∧
        ∀ θ ∈ Icc (e.2.first e.1) (e.2.last e.1),
          Tube.Near e.2.wR (e.2.centre (e.2.off e.1 θ)) (e.2.tight S) (X θ)
  | [], p, k, hk, h, hc, hcl, hn, e, he => by
    simp only [chainOk] at h
    obtain ⟨Y, hY, hN⟩ := piece_moving hv h hk
    simp only [Piece.ok, Bool.and_eq_true] at h
    have hg := Piece.good_of_tubeOk h.1
    have hle := first_le_last hg k
    have hend : chainEnd k p [] = p.last k := by simp [chainEnd, lastOf, halves]
    rw [hend] at hc hcl
    simp only [indexed, List.mem_singleton] at he
    subst he
    have h0 := hN _ ⟨le_rfl, hle⟩
    have hw : ∀ i, 0 ≤ p.wR i := fun i => by simpa [Piece.wR] using (hg.w_pos i).le
    have e0 : X (p.first k) = Y (p.first k) := by
      refine piece_unique hg hv hk ⟨le_rfl, hle⟩ (by rw [off_first]; exact hn)
        (fun i => (h0 i).trans (mul_le_mul_of_nonneg_right (Piece.tight_lt hg).le (hw i)))
        (hcl _ ⟨le_rfl, hle⟩) (hY.closes _ ⟨le_rfl, hle⟩)
    refine ⟨hk, hg, fun θ hθ => ?_⟩
    rw [hY.unique X hc hcl e0 θ hθ]
    exact hN θ hθ
  | q :: qs, p, k, hk, h, hc, hcl, hn, e, he => by
    simp only [chainOk, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨m, hm, hfit, hang, hnear⟩ := joins_spec hk h2
    obtain ⟨hle', -⟩ := chain_moving hv hfit h3
    obtain ⟨Y, hY, hN⟩ := piece_moving hv h1 hk
    simp only [Piece.ok, Bool.and_eq_true] at h1
    have hg := Piece.good_of_tubeOk h1.1
    have hle := first_le_last hg k
    have hend : chainEnd k p (q :: qs) = chainEnd (k + m) q qs := by
      simp only [chainEnd, lastOf, halves, ← hm, Nat.add_assoc]
    rw [hend] at hc hcl
    rw [hang] at hle'
    have hw : ∀ i, 0 ≤ p.wR i := fun i => by simpa [Piece.wR] using (hg.w_pos i).le
    have sub1 : Icc (p.first k) (p.last k) ⊆ Icc (p.first k) (chainEnd (k + m) q qs) :=
      Icc_subset_Icc_right hle'
    have sub2 : Icc (p.last k) (chainEnd (k + m) q qs) ⊆
        Icc (p.first k) (chainEnd (k + m) q qs) := Icc_subset_Icc_left hle
    have h0 := hN _ ⟨le_rfl, hle⟩
    have e0 : X (p.first k) = Y (p.first k) := by
      refine piece_unique hg hv hk ⟨le_rfl, hle⟩ (by rw [off_first]; exact hn)
        (fun i => (h0 i).trans (mul_le_mul_of_nonneg_right (Piece.tight_lt hg).le (hw i)))
        (hcl _ (sub1 ⟨le_rfl, hle⟩)) (hY.closes _ ⟨le_rfl, hle⟩)
    have hXY := hY.unique X (hc.mono sub1) (fun θ h => hcl θ (sub1 h)) e0
    simp only [indexed, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨hk, hg, fun θ hθ => by rw [hXY θ hθ]; exact hN θ hθ⟩
    · have hstart : Tube.Near q.wR (q.centre (-(q.h : ℝ))) q.R (X (q.first (k + m))) := by
        rw [hang]
        refine hnear _ ?_
        rw [hXY _ ⟨hle, le_rfl⟩]
        have := hN _ ⟨hle, le_rfl⟩
        rwa [off_last] at this
      exact chain_in hv hfit h3 (by rw [hang]; exact hc.mono sub2)
        (by rw [hang]; exact fun θ h => hcl θ (sub2 h)) hstart e (by rw [hm]; exact he)

end Linkage

end Englib
