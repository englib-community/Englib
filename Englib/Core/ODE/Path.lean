/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.ODE.Path.Defs
public import Englib.Core.Elementary.RatAbs
public import Englib.Core.ODE.Coord

/-!
# Trajectories drawn as curves

`Englib.Core.ODE.Check` joins the solver's states by straight lines. A straight line cannot follow
a curve, so on a step of length `h` it misses the equation by about `h`: halving the steps only
halves the error, and accurate checks need many steps.

Here each step is a cubic curve: it goes through the state at the start, the middle and the end
of the step, plus a free cubic part that is 0 at those three points. The checker chooses the
middle (when the solver gives none) and the cubic part from the slopes of the equations at both
ends. Any choice is correct; a good one makes the miss small.

The miss (the *defect*) is bounded without losing this gain: the equation along the path is
rewritten as a formula of the time alone (`defF`), and bounded by its value at the middle of the
step plus its slope in time times half a step. The second part is a rough bound, so the step can
be cut in half `d` times and the bound taken on each piece (`DefectCut`, `DefectQ`).

## Main definitions

* `ODEPath.path`: the path through `y0`, `ym`, `y1` at the start, middle and end of a step, with
  cubic part `yc`.
* `ODEPath.defF`: the miss of the path, as a formula of the time.
* `ODEPath.DefectCut`, `ODEPath.DefectQ`: the defect check, on pieces of the step.

## Main statements

* `ODEPath.hasDerivAt_path`: the slope of the path.
* `ODEPath.path_mem`: **the path stays between its lowest and highest states, widened by a
  quarter of its bend and a tenth of its cubic part**.
* `ODEPath.miss_le_cut`, `ODEPath.defect_le`: **what the defect check gives**.

## Tags

ordinary differential equation, cubic interpolation, defect, higher order
-/

@[expose] public section

namespace Englib

namespace ODEPath

variable {n : Nat}

end ODEPath

end Englib

namespace Englib

namespace ODEPath

open ODECheck ODECoord

variable {n : Nat}

instance (fs : Fin n → Formula) (params : Array (Interval Rat)) (a b : Rat)
    (y0 ym yc y1 : Fin n → Rat)
    (d : Nat) (δ ε K R e : Rat) : Decidable (StepOkQQ fs params a b y0 ym yc y1 d δ ε K R e) := by
  unfold StepOkQQ; infer_instance

instance (gs : Fin n → Formula) (params : Array (Interval Rat)) (a b : Rat)
    (y0 ym yc y1 : Fin n → Rat)
    (d : Nat) (δ ε K R e : Rat) : Decidable (StepOkQEQ gs params a b y0 ym yc y1 d δ ε K R e) := by
  unfold StepOkQEQ; infer_instance

end ODEPath

end Englib

namespace Englib

namespace ODEPath

variable {n : Nat}

end ODEPath

end Englib

open Set

namespace Englib

namespace ODEPath

open ODECheck ODECoord

variable {n : ℕ}

/-- Where `t` lies in the step, from `0` at `a` to `1` at `b`. -/
noncomputable def frac (a b : ℚ) (t : ℝ) : ℝ := (t - a) / ((b : ℝ) - a)

/-- The cubic term: `s (s − 1) (2 s − 1)`. It is 0 at the start, middle and end of the step
(`s` = 0, 1/2, 1). -/
noncomputable def cub (s : ℝ) : ℝ := s * (s - 1) * (2 * s - 1)

/-- The path of a step through `y0`, `ym`, `y1` at its start, middle and end:
`y0 + s (y1 − y0) + s (s − 1) c + s (s − 1) (2 s − 1) yc`, with `s = frac a b t`, `c` the bend
and `yc` a free cubic part (with `yc = 0` the path is the parabola through the three states). -/
noncomputable def path (a b : ℚ) (y0 ym yc y1 : Fin n → ℚ) (t : ℝ) : Fin n → ℝ := fun j =>
  y0 j + frac a b t * (y1 j - y0 j) + frac a b t * (frac a b t - 1) * bend y0 ym y1 j +
    cub (frac a b t) * yc j

/-- The slope of the path: `((y1 − y0) + (2 s − 1) c + (6 s² − 6 s + 1) yc) / (b − a)`. -/
noncomputable def path' (a b : ℚ) (y0 ym yc y1 : Fin n → ℚ) (t : ℝ) : Fin n → ℝ := fun j =>
  ((y1 j - y0 j) + (2 * frac a b t - 1) * bend y0 ym y1 j +
    (6 * frac a b t ^ 2 - 6 * frac a b t + 1) * yc j) / ((b : ℝ) - a)

lemma hasDerivAt_frac (a b : ℚ) (t : ℝ) :
    HasDerivAt (frac a b) (1 / ((b : ℝ) - a)) t := by
  have := ((hasDerivAt_id t).sub_const (a : ℝ)).div_const ((b : ℝ) - a)
  change HasDerivAt (fun x => (x - (a : ℝ)) / ((b : ℝ) - a)) _ t
  simpa using this

/-- **The slope of the path.** -/
lemma hasDerivAt_path {a b : ℚ} (hab : a < b) (y0 ym yc y1 : Fin n → ℚ) (t : ℝ) :
    HasDerivAt (path a b y0 ym yc y1) (path' a b y0 ym yc y1 t) t := by
  have hh : ((b : ℝ) - a) ≠ 0 := by
    have : (a : ℝ) < b := by exact_mod_cast hab
    linarith
  refine hasDerivAt_pi.2 fun j => ?_
  have hs := hasDerivAt_frac a b t
  have h := (((hs.const_mul ((y1 j : ℝ) - y0 j)).const_add (y0 j : ℝ)).add
    ((hs.mul (hs.sub_const 1)).mul_const (bend y0 ym y1 j : ℝ))).add
    (((hs.mul (hs.sub_const 1)).mul ((hs.const_mul 2).sub_const 1)).mul_const (yc j : ℝ))
  convert h using 1
  · funext x; simp only [path, cub, Pi.add_apply, Pi.mul_apply]; ring
  · simp only [path', Pi.mul_apply]; field_simp; ring

lemma continuous_path (a b : ℚ) (y0 ym yc y1 : Fin n → ℚ) : Continuous (path a b y0 ym yc y1) := by
  unfold path frac cub; fun_prop

lemma path_start (a b : ℚ) (y0 ym yc y1 : Fin n → ℚ) :
    path a b y0 ym yc y1 a = toRv y0 := by
  funext j; simp only [path, cub, frac, sub_self, zero_div, zero_mul, add_zero, toRv]

lemma path_end {a b : ℚ} (hab : a < b) (y0 ym yc y1 : Fin n → ℚ) :
    path a b y0 ym yc y1 b = toRv y1 := by
  have hh : ((b : ℝ) - a) ≠ 0 := by
    have : (a : ℝ) < b := by exact_mod_cast hab
    linarith
  funext j; simp [path, cub, frac, toRv, div_self hh]

/-- A low bound of the path on the step, minus `r`: the lower end, minus a quarter of the bend
when the path bends up (it can then dip below its ends), minus `cubMax` times the cubic part. -/
def lowQ (y0 ym yc y1 : Fin n → ℚ) (r : ℚ) : Fin n → ℚ := fun j =>
  min (y0 j) (y1 j) - max (bend y0 ym y1 j) 0 / 4 - cubMax * |yc j| - r

/-- The checker's `lowQQ` (over `ℚ`, in `Defs`) is `lowQ`. -/
theorem lowQQ_eq (y0 ym yc y1 : Fin n → ℚ) (r : ℚ) (a0 : Fin n) :
    lowQQ y0 ym yc y1 r a0 = lowQ y0 ym yc y1 r a0 := by simp only [lowQQ, lowQ, Rat.abs_eq_abs]

/-- A high bound of the path on the step, plus `r`: the higher end, plus a quarter of the bend
when the path bends down (it can then rise above its ends), plus `cubMax` times the cubic part. -/
def highQ (y0 ym yc y1 : Fin n → ℚ) (r : ℚ) : Fin n → ℚ := fun j =>
  max (y0 j) (y1 j) + max (-bend y0 ym y1 j) 0 / 4 + cubMax * |yc j| + r

/-- The checker's `highQQ` (over `ℚ`, in `Defs`) is `highQ`. -/
theorem highQQ_eq (y0 ym yc y1 : Fin n → ℚ) (r : ℚ) (a0 : Fin n) :
    highQQ y0 ym yc y1 r a0 = highQ y0 ym yc y1 r a0 := by simp only [highQQ, highQ, Rat.abs_eq_abs]

/-- **The cubic term stays between `−1/10` and `1/10` on the step.** -/
lemma abs_cub_le {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) : |cub s| ≤ (cubMax : ℝ) := by
  have h0 : 0 ≤ 1 - s := by linarith
  simp only [cub, cubMax]
  push_cast
  rw [abs_le]
  constructor
  -- Its lowest point is near `s = 0.79`: the term plus `1/10` is at least
  -- `2 (s − 79/100)² (s + 8/100)` plus a small linear part that stays positive.
  · nlinarith [mul_nonneg (sq_nonneg (s - 79 / 100)) (by linarith : (0 : ℝ) ≤ s + 8 / 100)]
  -- Its highest point is near `s = 0.21`, the same way.
  · nlinarith [mul_nonneg (sq_nonneg (s - 21 / 100)) (by linarith : (0 : ℝ) ≤ 108 / 100 - s)]

/-- **On the step, the path stays between its lower and higher end, widened by a quarter of
its bend on the side it bends to and by `cubMax` times its cubic part.** -/
lemma path_mem {a b : ℚ} (hab : a < b) (y0 ym yc y1 : Fin n → ℚ) {r : ℚ} (hr : 0 ≤ r) {t : ℝ}
    (ht : t ∈ Icc (a : ℝ) b) (j : Fin n) :
    ((lowQ y0 ym yc y1 r j : ℚ) : ℝ) ≤ path a b y0 ym yc y1 t j ∧
      path a b y0 ym yc y1 t j ≤ ((highQ y0 ym yc y1 r j : ℚ) : ℝ) := by
  have hh : (0 : ℝ) < b - a := by
    have : (a : ℝ) < b := by exact_mod_cast hab
    linarith
  set s := frac a b t with hs
  have s0 : 0 ≤ s := div_nonneg (by linarith [ht.1]) hh.le
  have s1 : s ≤ 1 := by rw [hs, frac, div_le_one hh]; linarith [ht.2]
  set c : ℝ := (bend y0 ym y1 j : ℝ)
  have u1 : -(1 / 4) ≤ s * (s - 1) := by nlinarith [sq_nonneg (s - 1 / 2)]
  have u2 : s * (s - 1) ≤ 0 := by nlinarith
  have hq' : -(max c 0 / 4) ≤ s * (s - 1) * c ∧ s * (s - 1) * c ≤ max (-c) 0 / 4 := by
    rcases le_total 0 c with hc | hc
    · rw [max_eq_left hc, max_eq_right (by linarith)]
      constructor <;> nlinarith
    · rw [max_eq_right hc, max_eq_left (by linarith)]
      constructor <;> nlinarith
  have e : path a b y0 ym yc y1 t j =
      (1 - s) * y0 j + s * y1 j + s * (s - 1) * c + cub s * yc j := by
    simp only [path, ← hs]; ring
  rw [e]
  have hr' : (0 : ℝ) ≤ r := by exact_mod_cast hr
  have hk : |cub s * yc j| ≤ (cubMax : ℝ) * |(yc j : ℝ)| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_cub_le s0 s1) (abs_nonneg _)
  have hk' := abs_le.1 hk
  simp only [lowQ, highQ]
  push_cast
  constructor
  · have h1 := min_le_left ((y0 j : ℚ) : ℝ) (y1 j)
    have h2 := min_le_right ((y0 j : ℚ) : ℝ) (y1 j)
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - s),
      mul_le_mul_of_nonneg_left h2 s0]
  · have h1 := le_max_left ((y0 j : ℚ) : ℝ) (y1 j)
    have h2 := le_max_right ((y0 j : ℚ) : ℝ) (y1 j)
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - s),
      mul_le_mul_of_nonneg_left h2 s0]

/-! ### The miss of the path, as a formula of the time -/

lemma eval_fracF (a b : ℚ) (w : Fin n → ℝ) (t : ℝ) (p : ℕ → ℝ) :
    (fracF n a b).eval (env n w t p) = frac a b t := by
  simp [fracF, Formula.eval, env, frac, div_eq_inv_mul]

lemma env_along (a b : ℚ) (y0 ym yc y1 : Fin n → ℚ) (w : Fin n → ℝ) (t : ℝ) (p : ℕ → ℝ) :
    (fun j => (along a b y0 ym yc y1 j).eval (env n w t p)) =
      env n (path a b y0 ym yc y1 t) t p := by
  funext j
  by_cases h : j < n
  · simp only [along, h, dite_true, pathF, Formula.eval, eval_fracF, env, path, cub]
    push_cast; ring
  · simp [along, h, Formula.eval, env]

/-- **The formula `defF` is the miss of the path.** -/
lemma eval_defF (fs : Fin n → Formula) (a b : ℚ) (y0 ym yc y1 : Fin n → ℚ) (i : Fin n)
    (w : Fin n → ℝ) (t : ℝ) (p : ℕ → ℝ) :
    (defF fs a b y0 ym yc y1 i).eval (env n w t p) =
      field fs p t (path a b y0 ym yc y1 t) i - path' a b y0 ym yc y1 t i := by
  simp only [defF, Formula.eval, Formula.eval_subst, env_along, field, pathF', eval_fracF, path']
  push_cast
  ring

/-- The defect check for equation `i`: at the middle of the step the miss lies in `J`, its slope
in time on the step lies in `S`, and `|J| + |S| (b − a) / 2 ≤ ε`. -/
def DefectAtQ (f : Formula) (n : ℕ) (a b : ℚ) (params : Array (Interval ℚ)) (ε : ℚ) : Prop :=
  match Formula.enclose (tbox n ⟨(a + b) / 2, (a + b) / 2⟩ params) f,
    Formula.slope (tbox n ⟨a, b⟩ params) n f with
  | some J, some S => absHi (some J) + absHi (some S) * ((b - a) / 2) ≤ ε
  | _, _ => False

/-- The checker's `DefectAtQQ` (over `ℚ`, in `Defs`) is `DefectAtQ`. -/
theorem DefectAtQQ_eq (f : Formula) (n : ℕ) (a b : ℚ) (params : Array (Interval ℚ)) (ε : ℚ) :
    DefectAtQQ f n a b params ε = DefectAtQ f n a b params ε := by
  simp only [DefectAtQQ, DefectAtQ, Englib.ODECheck.absHiQ_eq, Englib.Formula.slopeQ_eq,
      Englib.Formula.encloseQ_eq]; rfl

instance (f : Formula) (n : ℕ) (a b : ℚ) (params : Array (Interval ℚ)) (ε : ℚ) :
    Decidable (DefectAtQ f n a b params ε) := by
  unfold DefectAtQ; split <;> infer_instance

lemma env_update (w : Fin n → ℝ) (t s : ℝ) (p : ℕ → ℝ) :
    env n w s p = Function.update (env n w t p) n s := by
  funext j
  by_cases h : j = n
  · subst h; simp [env]
  · rw [Function.update_of_ne h]
    simp only [env]
    split_ifs <;> rfl

/-- **What the defect check gives, for any formula `f`**: on `[a, b]`, for parameters in their
ranges, `f` (with the state values at 0) stays within `ε` of 0. -/
lemma miss_le {f : Formula} {params : Array (Interval ℚ)} {a b ε : ℚ}
    (hi : DefectAtQ f n a b params ε) {p : ℕ → ℝ}
    (hp : ParamsIn params p) {t : ℝ} (ht : t ∈ Icc (a : ℝ) b) :
    |f.eval (env n 0 t p)| ≤ ε := by
  unfold DefectAtQ at hi
  split at hi
  · rename_i J S hJ hS
    set m : ℝ := (((a + b) / 2 : ℚ) : ℝ)
    have hz : ∀ j : Fin n, ((0 : ℚ) : ℝ) ≤ (0 : Fin n → ℝ) j ∧ (0 : Fin n → ℝ) j ≤ ((0 : ℚ) : ℝ) :=
      fun j => by simp
    have hab : (a : ℝ) ≤ b := ht.1.trans ht.2
    have hmI : Interval.Mem m (Formula.toR ⟨a, b⟩) := by
      constructor <;> simp only [m, Formula.toR] <;> push_cast <;> linarith
    have hm1 := inBox (tI := ⟨(a + b) / 2, (a + b) / 2⟩) hz
      (t := m) ⟨le_rfl, le_rfl⟩ hp
    have hm2 := inBox (tI := ⟨a, b⟩) hz hmI hp
    have ht2 := inBox (tI := ⟨a, b⟩) hz (t := t) ht hp
    have hJm := Formula.mem_enclose hm1 f hJ
    rw [env_update _ m t p] at ht2
    rw [env_update _ m m p] at hm2
    obtain ⟨σ, hσ, e⟩ := Formula.slope_mem hm2 ht2 f hS
    rw [← env_update, ← env_update] at e
    have hσ' := abs_le_absHi hσ
    have hJ' : |f.eval (env n 0 m p)| ≤ (absHi (some J) : ℝ) := abs_le_absHi hJm
    have htm : |t - m| ≤ ((b : ℝ) - a) / 2 := by
      rw [abs_le]; simp only [m]; push_cast; constructor <;> linarith [ht.1, ht.2]
    have hi' : ((absHi (some J) + absHi (some S) * ((b - a) / 2) : ℚ) : ℝ) ≤ ε := by
      exact_mod_cast hi
    push_cast at hi'
    have e2 : f.eval (env n 0 t p) = f.eval (env n 0 m p) + σ * (t - m) := by linarith
    rw [e2]
    calc |f.eval (env n 0 m p) + σ * (t - m)| ≤ |f.eval (env n 0 m p)| + |σ| * |t - m| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ (absHi (some J) : ℝ) + (absHi (some S) : ℝ) * (((b : ℝ) - a) / 2) := by
          gcongr
          exact (abs_nonneg σ).trans hσ'
      _ ≤ ε := hi'
  · exact hi.elim

/-- The defect check of formula `f` on `[a, b]` cut in half `d` times (`2^d` pieces of equal
length): `DefectAtQ` on every piece. Small pieces make the part of the bound that comes from the
slope in time small. -/
def DefectCut (f : Formula) (n : ℕ) (params : Array (Interval ℚ)) (ε : ℚ) :
    ℕ → ℚ → ℚ → Prop
  | 0, a, b => DefectAtQ f n a b params ε
  | d + 1, a, b => DefectCut f n params ε d a ((a + b) / 2) ∧
      DefectCut f n params ε d ((a + b) / 2) b

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- The checker's `DefectCutQ` (over `ℚ`, in `Defs`) is `DefectCut`. -/
theorem DefectCutQ_eq (f : Formula) (n : ℕ) (params : Array (Interval ℚ)) (ε : ℚ) (a0 : ℕ)
    (a1 : ℚ) (a2 : ℚ) :
    DefectCutQ f n params ε a0 a1 a2 = DefectCut f n params ε a0 a1 a2 := by
  fun_induction DefectCutQ f n params ε a0 a1 a2 <;>
    simp +zetaDelta only [DefectCutQ, DefectCut, DefectAtQQ_eq,
      (by ext; simp only [DefectAtQQ_eq] : @DefectAtQQ = @DefectAtQ), Rat.cast_id, *] <;>
    (try split_ifs) <;>
    first | rfl | (exfalso; linarith) | simp_all

instance decDefectCut (f : Formula) (n : ℕ) (params : Array (Interval ℚ)) (ε : ℚ) :
    ∀ d a b, Decidable (DefectCut f n params ε d a b)
  | 0, a, b => by unfold DefectCut; infer_instance
  | d + 1, a, b => by
    unfold DefectCut
    exact @instDecidableAnd _ _ (decDefectCut f n params ε d _ _)
      (decDefectCut f n params ε d _ _)

/-- **What the cut defect check gives**: on `[a, b]`, for parameters in their ranges, `f` (with
the state values at 0) stays within `ε` of 0. -/
lemma miss_le_cut {f : Formula} {params : Array (Interval ℚ)} {ε : ℚ} {p : ℕ → ℝ}
    (hp : ParamsIn params p) : ∀ (d : ℕ) (a b : ℚ), DefectCut f n params ε d a b →
      ∀ t ∈ Icc (a : ℝ) b, |f.eval (env n 0 t p)| ≤ ε
  | 0, _, _, h, _, ht => miss_le h hp ht
  | d + 1, a, b, h, t, ht => by
    rcases le_total t (((a + b) / 2 : ℚ) : ℝ) with hm | hm
    · exact miss_le_cut hp d _ _ h.1 t ⟨ht.1, hm⟩
    · exact miss_le_cut hp d _ _ h.2 t ⟨hm, ht.2⟩

/-- **What the defect check of one equation gives**: on the step, for parameters in their
ranges, the path misses equation `i` by at most `ε`. -/
lemma defect_le_at {fs : Fin n → Formula} {params : Array (Interval ℚ)} {a b : ℚ}
    {y0 ym yc y1 : Fin n → ℚ} {d : ℕ} {ε : ℚ} {i : Fin n}
    (hi : DefectCut (defF fs a b y0 ym yc y1 i) n params ε d a b) {p : ℕ → ℝ}
    (hp : ParamsIn params p) {t : ℝ} (ht : t ∈ Icc (a : ℝ) b) :
    |field fs p t (path a b y0 ym yc y1 t) i - path' a b y0 ym yc y1 t i| ≤ ε := by
  rw [← eval_defF fs a b y0 ym yc y1 i 0 t p]
  exact miss_le_cut hp d a b hi t ht

/-- The defect check of a step, cut in half `d` times: every equation misses by at most `ε`. -/
def DefectQ (fs : Fin n → Formula) (params : Array (Interval ℚ)) (a b : ℚ)
    (y0 ym yc y1 : Fin n → ℚ) (d : ℕ) (ε : ℚ) : Prop :=
  ∀ i, DefectCut (defF fs a b y0 ym yc y1 i) n params ε d a b

/-- The checker's `DefectQQ` (over `ℚ`, in `Defs`) is `DefectQ`. -/
theorem DefectQQ_eq (fs : Fin n → Formula) (params : Array (Interval ℚ)) (a b : ℚ)
    (y0 ym yc y1 : Fin n → ℚ) (d : ℕ) (ε : ℚ) :
    DefectQQ fs params a b y0 ym yc y1 d ε = DefectQ fs params a b y0 ym yc y1 d ε :=
  by simp only [DefectQQ, DefectQ, DefectCutQ_eq]

instance (fs : Fin n → Formula) (params : Array (Interval ℚ)) (a b : ℚ)
    (y0 ym yc y1 : Fin n → ℚ) (d : ℕ) (ε : ℚ) :
    Decidable (DefectQ fs params a b y0 ym yc y1 d ε) := by
  unfold DefectQ; infer_instance

/-- **What the defect check gives**: on the step, for parameters in their ranges, the path
misses equation `i` by at most `ε`. -/
lemma defect_le {fs : Fin n → Formula} {params : Array (Interval ℚ)} {a b : ℚ}
    {y0 ym yc y1 : Fin n → ℚ} {d : ℕ} {ε : ℚ} (h : DefectQ fs params a b y0 ym yc y1 d ε)
    {p : ℕ → ℝ}
    (hp : ParamsIn params p) {t : ℝ} (ht : t ∈ Icc (a : ℝ) b) (i : Fin n) :
    |field fs p t (path a b y0 ym yc y1 t) i - path' a b y0 ym yc y1 t i| ≤ ε :=
  defect_le_at (h i) hp ht

/-! ### Steps on paths -/

/-- The checks of one step on a path, errors measured by their largest value: start error
`δ > 0`, defect `ε`, rate `K` (any sign), tube radius `R`, end error `e`. -/
def StepOkQ (fs : Fin n → Formula) (params : Array (Interval ℚ)) (a b : ℚ)
    (y0 ym yc y1 : Fin n → ℚ) (d : ℕ) (δ ε K R e : ℚ) : Prop :=
  a < b ∧ 0 < δ ∧ 0 ≤ ε ∧ DefectQ fs params a b y0 ym yc y1 d ε ∧
    RateOk fs (box n (lowQ y0 ym yc y1 R) (highQ y0 ym yc y1 R) ⟨a, b⟩ params) K ∧
    gbUp δ K ε (b - a) ≤ e ∧ δ < R ∧ e < R

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- The checker's `StepOkQQ` (over `ℚ`, in `Defs`) is `StepOkQ`. -/
theorem StepOkQQ_eq (fs : Fin n → Formula) (params : Array (Interval ℚ)) (a b : ℚ)
    (y0 ym yc y1 : Fin n → ℚ) (d : ℕ) (δ ε K R e : ℚ) :
    StepOkQQ fs params a b y0 ym yc y1 d δ ε K R e =
      StepOkQ fs params a b y0 ym yc y1 d δ ε K R e := by
  simp only [StepOkQQ, StepOkQ, (by ext; simp only [lowQQ_eq] : @lowQQ = @lowQ),
      (by ext; simp only [highQQ_eq] : @highQQ = @highQ),
      (by ext; simp only [DefectQQ_eq] : @DefectQQ = @DefectQ),
      (by ext; simp only [Englib.ODECheck.RateOkQ_eq] : @Englib.ODECheck.RateOkQ =
        @Englib.ODECheck.RateOk), (by ext; simp only [Englib.ODECheck.gbUpQ_eq] :
        @Englib.ODECheck.gbUpQ = @Englib.ODECheck.gbUp)]

instance (fs : Fin n → Formula) (params : Array (Interval ℚ)) (a b : ℚ) (y0 ym yc y1 : Fin n → ℚ)
    (d : ℕ) (δ ε K R e : ℚ) : Decidable (StepOkQ fs params a b y0 ym yc y1 d δ ε K R e) := by
  unfold StepOkQ; infer_instance

/-- The same, errors measured as one length (for the system in new coordinates): defect `ε` in
each value, so `n ε` as a length, and the rate of `ODECoord.RateOkE`. -/
def StepOkQE (gs : Fin n → Formula) (params : Array (Interval ℚ)) (a b : ℚ)
    (y0 ym yc y1 : Fin n → ℚ) (d : ℕ) (δ ε K R e : ℚ) : Prop :=
  a < b ∧ 0 < δ ∧ 0 ≤ ε ∧ DefectQ gs params a b y0 ym yc y1 d ε ∧
    RateOkE gs (box n (lowQ y0 ym yc y1 R) (highQ y0 ym yc y1 R) ⟨a, b⟩ params) K ∧
    gbUp δ K (n * ε) (b - a) ≤ e ∧ δ < R ∧ e < R

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- The checker's `StepOkQEQ` (over `ℚ`, in `Defs`) is `StepOkQE`. -/
theorem StepOkQEQ_eq (gs : Fin n → Formula) (params : Array (Interval ℚ)) (a b : ℚ)
    (y0 ym yc y1 : Fin n → ℚ) (d : ℕ) (δ ε K R e : ℚ) :
    StepOkQEQ gs params a b y0 ym yc y1 d δ ε K R e =
      StepOkQE gs params a b y0 ym yc y1 d δ ε K R e := by
  simp only [StepOkQEQ, StepOkQE, (by ext; simp only [lowQQ_eq] : @lowQQ = @lowQ),
      (by ext; simp only [highQQ_eq] : @highQQ = @highQ),
      (by ext; simp only [DefectQQ_eq] : @DefectQQ = @DefectQ),
      (by ext; simp only [Englib.ODECoord.RateOkEQ_eq] : @Englib.ODECoord.RateOkEQ =
        @Englib.ODECoord.RateOkE), (by ext; simp only [Englib.ODECheck.gbUpQ_eq] :
        @Englib.ODECheck.gbUpQ = @Englib.ODECheck.gbUp)]

instance (gs : Fin n → Formula) (params : Array (Interval ℚ)) (a b : ℚ) (y0 ym yc y1 : Fin n → ℚ)
    (d : ℕ) (δ ε K R e : ℚ) : Decidable (StepOkQE gs params a b y0 ym yc y1 d δ ε K R e) := by
  unfold StepOkQE; infer_instance

/-- A state within `R` of the path (in every value) lies in the box of the rate check. -/
lemma near_mem {a b : ℚ} (hab : a < b) (y0 ym yc y1 : Fin n → ℚ) {R : ℚ} {t : ℝ}
    (ht : t ∈ Icc (a : ℝ) b) {z : Fin n → ℝ}
    (hz : ∀ j, |z j - path a b y0 ym yc y1 t j| ≤ R) (j : Fin n) :
    ((lowQ y0 ym yc y1 R j : ℚ) : ℝ) ≤ z j ∧ z j ≤ ((highQ y0 ym yc y1 R j : ℚ) : ℝ) := by
  have hl := path_mem hab y0 ym yc y1 le_rfl ht j
  have := abs_le.1 (hz j)
  simp only [lowQ, highQ] at hl ⊢
  push_cast at hl ⊢
  constructor <;> linarith [hl.1, hl.2, this.1, this.2]

/-- **On a checked step, every true solution that starts within `δ` (in every value) stays within
`max δ e` of the path, and ends within `e` of the last state.** -/
theorem step_boundQ {fs : Fin n → Formula} {params : Array (Interval ℚ)} {a b : ℚ}
    {y0 ym yc y1 : Fin n → ℚ} {d : ℕ} {δ ε K R e : ℚ}
    (h : StepOkQ fs params a b y0 ym yc y1 d δ ε K R e)
    {p : ℕ → ℝ} (hp : ParamsIn params p) {x : ℝ → Fin n → ℝ}
    (hc : ContinuousOn x (Icc (a : ℝ) b))
    (hx : ∀ t ∈ Ico (a : ℝ) b, HasDerivWithinAt x (field fs p t (x t)) (Ici t) t)
    (h0 : ‖x a - toRv y0‖ ≤ δ) :
    (∀ t ∈ Icc (a : ℝ) b, ‖x t - path a b y0 ym yc y1 t‖ ≤ max δ e) ∧ ‖x b - toRv y1‖ ≤ e := by
  obtain ⟨hab, hδ, hε, hdef, hrate, hgb, hδR, heR⟩ := h
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab.le
  have hR : (0 : ℚ) ≤ R := by linarith
  have tI : ∀ t ∈ Icc (a : ℝ) b, Interval.Mem t (Formula.toR ⟨a, b⟩) := fun t ht => ht
  have hgb' : gronwallBound δ K ε ((b : ℝ) - a) ≤ e := by
    have := gronwallBound_le_gbUp (K := K) (h := b - a) hδ.le hε
    push_cast at this
    exact this.trans (by exact_mod_cast hgb)
  have hmax : ∀ t ∈ Icc (a : ℝ) b, gronwallBound δ K ε (t - a) ≤ max (δ : ℝ) e := by
    intro t ht
    refine (ODE.gronwallBound_le_max (by linarith [ht.1]) (by linarith [ht.2] :
      t - a ≤ (b : ℝ) - a)).trans ?_
    exact max_le_max le_rfl hgb'
  have hmR : max (δ : ℝ) e < R := by
    rw [max_lt_iff]; constructor <;> exact_mod_cast (by assumption : _ < R)
  have key := ODE.tube_bound_max_path (F := field fs p) (x := x) (y := path a b y0 ym yc y1)
    (y' := path' a b y0 ym yc y1) (δ := δ) (μ := K) (ε := ε) (R := R) (R' := max (δ : ℝ) e) hab'
    (continuous_path a b y0 ym yc y1).continuousOn
    (fun t _ => (hasDerivAt_path hab y0 ym yc y1 t).hasDerivWithinAt)
    (by exact_mod_cast hδ) (by exact_mod_cast hε) ?_ ?_ hmax hmR hc hx
    (by rw [path_start]; exact h0)
  · refine ⟨fun t ht => ?_, ?_⟩
    · have := (key t ht).trans (hmax t ht)
      simpa only [Rat.cast_max] using this
    · have := (key b ⟨hab', le_rfl⟩).trans hgb'
      rwa [path_end hab] at this
  · intro t ht
    refine (pi_norm_le_iff_of_nonneg (by exact_mod_cast hε)).2 fun i => ?_
    rw [Real.norm_eq_abs, Pi.sub_apply]
    exact defect_le hdef hp ht i
  · intro t ht z hz i hi'
    have hzj := near_mem hab y0 ym yc y1 ht (fun j => by
      have := norm_le_pi_norm (z - path a b y0 ym yc y1 t) j
      rw [Real.norm_eq_abs, Pi.sub_apply] at this
      exact this.trans hz)
    exact rate_le hrate hzj (fun j => path_mem hab y0 ym yc y1 hR ht j) (tI t ht) hp i hi'

/-- **The same, errors measured as one length.** -/
theorem step_boundQE {gs : Fin n → Formula} {params : Array (Interval ℚ)} {a b : ℚ}
    {y0 ym yc y1 : Fin n → ℚ} {d : ℕ} {δ ε K R e : ℚ}
    (h : StepOkQE gs params a b y0 ym yc y1 d δ ε K R e)
    {p : ℕ → ℝ} (hp : ParamsIn params p) {w : ℝ → Fin n → ℝ}
    (hc : ContinuousOn w (Icc (a : ℝ) b))
    (hw : ∀ t ∈ Ico (a : ℝ) b, HasDerivWithinAt w (field gs p t (w t)) (Ici t) t)
    (h0 : ODE.en (w a - toRv y0) ≤ δ) :
    (∀ t ∈ Icc (a : ℝ) b, ODE.en (w t - path a b y0 ym yc y1 t) ≤ max δ e) ∧
      ODE.en (w b - toRv y1) ≤ e := by
  obtain ⟨hab, hδ, hε, hdef, hrate, hgb, hδR, heR⟩ := h
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab.le
  have hR : (0 : ℚ) ≤ R := by linarith
  have hnε : (0 : ℚ) ≤ n * ε := by positivity
  have tI : ∀ t ∈ Icc (a : ℝ) b, Interval.Mem t (Formula.toR ⟨a, b⟩) := fun t ht => ht
  have hgb' : gronwallBound δ K ((n * ε : ℚ) : ℝ) ((b : ℝ) - a) ≤ e := by
    have := gronwallBound_le_gbUp (K := K) (h := b - a) hδ.le hnε
    push_cast at this ⊢
    exact this.trans (by exact_mod_cast hgb)
  have hmax : ∀ t ∈ Icc (a : ℝ) b,
      gronwallBound δ K ((n * ε : ℚ) : ℝ) (t - a) ≤ max (δ : ℝ) e := by
    intro t ht
    refine (ODE.gronwallBound_le_max (by linarith [ht.1]) (by linarith [ht.2] :
      t - a ≤ (b : ℝ) - a)).trans ?_
    exact max_le_max le_rfl hgb'
  have hmR : max (δ : ℝ) e < R := by
    rw [max_lt_iff]; constructor <;> exact_mod_cast (by assumption : _ < R)
  have key := ODE.tube_bound_en_path (F := field gs p) (x := w) (y := path a b y0 ym yc y1)
    (y' := path' a b y0 ym yc y1) (δ := δ) (μ := K) (ε := ((n * ε : ℚ) : ℝ)) (R := R)
    (R' := max (δ : ℝ) e) hab' (continuous_path a b y0 ym yc y1).continuousOn
    (fun t _ => (hasDerivAt_path hab y0 ym yc y1 t).hasDerivWithinAt)
    (by exact_mod_cast hδ) (by exact_mod_cast hnε) ?_ ?_ hmax hmR hc hw
    (by rw [path_start]; exact h0)
  · refine ⟨fun t ht => ?_, ?_⟩
    · have := (key t ht).trans (hmax t ht)
      simpa only [Rat.cast_max] using this
    · have := (key b ⟨hab', le_rfl⟩).trans hgb'
      rwa [path_end hab] at this
  · intro t ht
    refine (ODE.en_le_sum _).trans ?_
    calc ∑ i, |(field gs p t (path a b y0 ym yc y1 t) - path' a b y0 ym yc y1 t) i|
        ≤ ∑ _i : Fin n, (ε : ℝ) := Finset.sum_le_sum fun i _ => by
          rw [Pi.sub_apply]; exact defect_le hdef hp ht i
      _ = ((n * ε : ℚ) : ℝ) := by simp
  · intro t ht z hz
    have hzj := near_mem hab y0 ym yc y1 ht (fun j => by
      have := ODE.abs_le_en (z - path a b y0 ym yc y1 t) j
      rw [Pi.sub_apply] at this
      exact this.trans hz)
    exact rateE_le hrate hzj (fun j => path_mem hab y0 ym yc y1 hR ht j) (tI t ht) hp

/-- The path commutes with a matrix: the path of `M y` is `M` times the path of `y`. -/
lemma path_mvQ (a b : ℚ) (M : Fin n → Fin n → ℚ) (y0 ym yc y1 : Fin n → ℚ) (t : ℝ) :
    path a b (mvQ M y0) (mvQ M ym) (mvQ M yc) (mvQ M y1) t = mv M (path a b y0 ym yc y1 t) := by
  funext i
  simp only [path, cub, bend, mvQ, mv]
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ### Trajectories of paths -/

/-- A trajectory of paths, errors measured by their largest value: times `T`, states `Y`,
middle states `M`, start error `δ ≤ E 0`, and every step checked. -/
def TrajOkQ (fs : Fin n → Formula) (params : Array (Interval ℚ)) (N : ℕ) (T : ℕ → ℚ)
    (Y M C : ℕ → Fin n → ℚ) (Dp : ℕ → ℕ) (δ : ℚ) (E Eps Ks : ℕ → ℚ) (R : ℚ) : Prop :=
  δ ≤ E 0 ∧ ∀ i < N, StepOkQ fs params (T i) (T (i + 1)) (Y i) (M i) (C i) (Y (i + 1)) (Dp i)
    (E i) (Eps i)
    (Ks i) R (E (i + 1))

/-- The checker's `TrajOkQQ` (over `ℚ`, in `Defs`) is `TrajOkQ`. -/
theorem TrajOkQQ_eq (fs : Fin n → Formula) (params : Array (Interval ℚ)) (N : ℕ) (T : ℕ → ℚ)
    (Y M C : ℕ → Fin n → ℚ) (Dp : ℕ → ℕ) (δ : ℚ) (E Eps Ks : ℕ → ℚ) (R : ℚ) :
    TrajOkQQ fs params N T Y M C Dp δ E Eps Ks R = TrajOkQ fs params N T Y M C Dp δ E Eps Ks R :=
  by simp only [TrajOkQQ, TrajOkQ, StepOkQQ_eq]

instance (fs : Fin n → Formula) (params : Array (Interval ℚ)) (N : ℕ) (T : ℕ → ℚ)
    (Y M C : ℕ → Fin n → ℚ) (Dp : ℕ → ℕ) (δ : ℚ) (E Eps Ks : ℕ → ℚ) (R : ℚ) :
    Decidable (TrajOkQ fs params N T Y M C Dp δ E Eps Ks R) := by
  unfold TrajOkQ; infer_instance

/-- A trajectory of paths in new coordinates `x = P w`, `w = Q x`: `P Q = I`, the start error
`δ` of the state becomes `allAbs Q · δ ≤ E 0`, and every step is checked in the new coordinates. -/
def TrajOkQE (fs : Fin n → Formula) (P Q : Fin n → Fin n → ℚ) (params : Array (Interval ℚ))
    (N : ℕ) (T : ℕ → ℚ) (Y M C : ℕ → Fin n → ℚ) (Dp : ℕ → ℕ) (δ : ℚ) (E Eps Ks : ℕ → ℚ)
    (R : ℚ) : Prop :=
  IsInv P Q ∧ allAbs Q * δ ≤ E 0 ∧
    ∀ i < N, StepOkQE (Gs P Q fs) params (T i) (T (i + 1)) (mvQ Q (Y i)) (mvQ Q (M i)) (mvQ Q (C i))
      (mvQ Q (Y (i + 1))) (Dp i) (E i) (Eps i) (Ks i) R (E (i + 1))

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- The checker's `TrajOkQEQ` (over `ℚ`, in `Defs`) is `TrajOkQE`. -/
theorem TrajOkQEQ_eq (fs : Fin n → Formula) (P Q : Fin n → Fin n → ℚ)
    (params : Array (Interval ℚ)) (N : ℕ) (T : ℕ → ℚ) (Y M C : ℕ → Fin n → ℚ) (Dp : ℕ → ℕ) (δ : ℚ)
    (E Eps Ks : ℕ → ℚ) (R : ℚ) :
    TrajOkQEQ fs P Q params N T Y M C Dp δ E Eps Ks R =
      TrajOkQE fs P Q params N T Y M C Dp δ E Eps Ks R := by
  simp only [TrajOkQEQ, TrajOkQE, (by ext; simp only [StepOkQEQ_eq] : @StepOkQEQ = @StepOkQE),
      (by ext; simp only [Englib.ODECoord.mvQQ_eq] : @Englib.ODECoord.mvQQ = @Englib.ODECoord.mvQ),
      (by ext; simp only [Englib.ODECoord.IsInvQ_eq] : @Englib.ODECoord.IsInvQ =
        @Englib.ODECoord.IsInv), (by ext; simp only [Englib.ODECoord.allAbsQ_eq] :
        @Englib.ODECoord.allAbsQ = @Englib.ODECoord.allAbs)]

instance (fs : Fin n → Formula) (P Q : Fin n → Fin n → ℚ) (params : Array (Interval ℚ))
    (N : ℕ) (T : ℕ → ℚ) (Y M C : ℕ → Fin n → ℚ) (Dp : ℕ → ℕ) (δ : ℚ) (E Eps Ks : ℕ → ℚ) (R : ℚ) :
    Decidable (TrajOkQE fs P Q params N T Y M C Dp δ E Eps Ks R) := by
  unfold TrajOkQE; infer_instance

/-- The limit check: on step `i`, value `j` of the path, widened by `w j` times the step's
error, stays within the limits (`w j = 1` for the largest value, `rowAbs P j` in new
coordinates). -/
def LimitsOkQ (w : Fin n → ℚ) (N : ℕ) (Y M C : ℕ → Fin n → ℚ) (E : ℕ → ℚ)
    (low high : Fin n → Option ℚ) : Prop :=
  ∀ i < N, ∀ j : Fin n,
    (∀ l ∈ low j, l ≤ lowQ (Y i) (M i) (C i) (Y (i + 1)) (w j * stepErr E i) j) ∧
    (∀ u ∈ high j, highQ (Y i) (M i) (C i) (Y (i + 1)) (w j * stepErr E i) j ≤ u)

/-- The checker's `LimitsOkQQ` (over `ℚ`, in `Defs`) is `LimitsOkQ`. -/
theorem LimitsOkQQ_eq (w : Fin n → ℚ) (N : ℕ) (Y M C : ℕ → Fin n → ℚ) (E : ℕ → ℚ)
    (low high : Fin n → Option ℚ) :
    LimitsOkQQ w N Y M C E low high = LimitsOkQ w N Y M C E low high :=
  by simp only [LimitsOkQQ, LimitsOkQ, lowQQ_eq, highQQ_eq]

instance (w : Fin n → ℚ) (N : ℕ) (Y M C : ℕ → Fin n → ℚ) (E : ℕ → ℚ)
    (low high : Fin n → Option ℚ) : Decidable (LimitsOkQ w N Y M C E low high) := by
  unfold LimitsOkQ; infer_instance

/-- From the error on a step to the limits: if value `j` is within `w j` times the step's error of
the path, the limit check keeps it within the limits. -/
lemma limits_of_near {w : Fin n → ℚ} {N : ℕ} {T : ℕ → ℚ} {Y M C : ℕ → Fin n → ℚ} {E : ℕ → ℚ}
    {low high : Fin n → Option ℚ} (hl : LimitsOkQ w N Y M C E low high) {i : ℕ} (hi : i < N)
    (hab : T i < T (i + 1)) {t : ℝ} (ht : t ∈ Icc (T i : ℝ) (T (i + 1))) (j : Fin n) {v : ℝ}
    (hv : |v - path (T i) (T (i + 1)) (Y i) (M i) (C i) (Y (i + 1)) t j| ≤
      ((w j * stepErr E i : ℚ) : ℝ)) :
    (∀ l ∈ low j, (l : ℝ) ≤ v) ∧ (∀ u ∈ high j, v ≤ u) := by
  have hm := path_mem hab (Y i) (M i) (C i) (Y (i + 1)) (le_rfl : (0 : ℚ) ≤ 0) ht j
  have hv' := abs_le.1 hv
  obtain ⟨hl1, hl2⟩ := hl i hi j
  simp only [lowQ, highQ] at hm hl1 hl2
  push_cast at hm hv'
  constructor
  · intro l hlj
    have c : (l : ℝ) ≤ ((min (Y i j) (Y (i + 1) j) - max (bend (Y i) (M i) (Y (i + 1)) j) 0 / 4 -
        cubMax * |C i j| - w j * stepErr E i : ℚ) : ℝ) := by exact_mod_cast hl1 l hlj
    push_cast at c
    linarith [hm.1]
  · intro u huj
    have c : ((max (Y i j) (Y (i + 1) j) + max (-bend (Y i) (M i) (Y (i + 1)) j) 0 / 4 +
        cubMax * |C i j| + w j * stepErr E i : ℚ) : ℝ) ≤ u := by exact_mod_cast hl2 u huj
    push_cast at c
    linarith [hm.2]

/-- **Every true solution that starts within `δ` of the first state (in every value) stays within
the limits at every time from `T 0` to `T N`** (errors measured by their largest value). -/
theorem within_limitsQ {fs : Fin n → Formula} {params : Array (Interval ℚ)} {N : ℕ} (hN : 0 < N)
    {T : ℕ → ℚ} {Y M C : ℕ → Fin n → ℚ} {Dp : ℕ → ℕ} {δ : ℚ} {E Eps Ks : ℕ → ℚ} {R : ℚ}
    {low high : Fin n → Option ℚ} (h : TrajOkQ fs params N T Y M C Dp δ E Eps Ks R)
    (hl : LimitsOkQ (fun _ => 1) N Y M C E low high) {p : ℕ → ℝ} (hp : ParamsIn params p)
    {x : ℝ → Fin n → ℝ} (hc : ContinuousOn x (Icc (T 0 : ℝ) (T N)))
    (hx : ∀ t ∈ Ico (T 0 : ℝ) (T N), HasDerivWithinAt x (field fs p t (x t)) (Ici t) t)
    (h0 : ‖x (T 0) - toRv (Y 0)‖ ≤ δ) {t : ℝ} (ht : t ∈ Icc (T 0 : ℝ) (T N)) (j : Fin n) :
    (∀ l ∈ low j, (l : ℝ) ≤ x t j) ∧ (∀ u ∈ high j, x t j ≤ u) := by
  obtain ⟨hδE, hs⟩ := h
  have hT : ∀ i < N, T i < T (i + 1) := fun i hi => (hs i hi).1
  have hmono := times_mono hT
  have hsub : ∀ i < N, Icc (T i : ℝ) (T (i + 1)) ⊆ Icc (T 0 : ℝ) (T N) := by
    intro i hi
    apply Icc_subset_Icc
    · exact_mod_cast hmono 0 i (by omega) (by omega)
    · exact_mod_cast hmono (i + 1) N (by omega) le_rfl
  have stepAt : ∀ i < N, ‖x (T i) - toRv (Y i)‖ ≤ E i →
      (∀ t ∈ Icc (T i : ℝ) (T (i + 1)),
        ‖x t - path (T i) (T (i + 1)) (Y i) (M i) (C i) (Y (i + 1)) t‖ ≤ max (E i) (E (i + 1))) ∧
      ‖x (T (i + 1)) - toRv (Y (i + 1))‖ ≤ E (i + 1) := fun i hi hstart =>
    step_boundQ (hs i hi) hp (hc.mono (hsub i hi))
      (fun t ht => hx t ⟨(hsub i hi ⟨ht.1, ht.2.le⟩).1, lt_of_lt_of_le ht.2
        (hsub i hi ⟨ht.1.trans ht.2.le, le_rfl⟩).2⟩) hstart
  have node : ∀ i ≤ N, ‖x (T i) - toRv (Y i)‖ ≤ E i := by
    intro i
    induction i with
    | zero => intro _; exact h0.trans (by exact_mod_cast hδE)
    | succ i ih => intro hi; exact (stepAt i (by omega) (ih (by omega))).2
  obtain ⟨i, hi, hti⟩ := cover N hN hT ht.1 ht.2
  have hb := (stepAt i hi (node i hi.le)).1 t hti
  refine limits_of_near hl hi (hT i hi) hti j ?_
  have := norm_le_pi_norm (x t - path (T i) (T (i + 1)) (Y i) (M i) (C i) (Y (i + 1)) t) j
  rw [Real.norm_eq_abs, Pi.sub_apply] at this
  refine this.trans (hb.trans ?_)
  simp [stepErr]

/-- **In new coordinates: every true solution that starts within `δ` of the first state (in every
value) stays within the limits at every time from `T 0` to `T N`.** -/
theorem within_limitsQE {fs : Fin n → Formula} {P Q : Fin n → Fin n → ℚ}
    {params : Array (Interval ℚ)} {N : ℕ} (hN : 0 < N) {T : ℕ → ℚ} {Y M C : ℕ → Fin n → ℚ}
    {Dp : ℕ → ℕ} {δ : ℚ} {E Eps Ks : ℕ → ℚ} {R : ℚ} {low high : Fin n → Option ℚ}
    (h : TrajOkQE fs P Q params N T Y M C Dp δ E Eps Ks R)
    (hl : LimitsOkQ (rowAbs P) N Y M C E low high)
    {p : ℕ → ℝ} (hp : ParamsIn params p)
    {x : ℝ → Fin n → ℝ} (hc : ContinuousOn x (Icc (T 0 : ℝ) (T N)))
    (hx : ∀ t ∈ Ico (T 0 : ℝ) (T N), HasDerivWithinAt x (field fs p t (x t)) (Ici t) t)
    (h0 : ‖x (T 0) - toRv (Y 0)‖ ≤ δ) {t : ℝ} (ht : t ∈ Icc (T 0 : ℝ) (T N)) (j : Fin n) :
    (∀ l ∈ low j, (l : ℝ) ≤ x t j) ∧ (∀ u ∈ high j, x t j ≤ u) := by
  obtain ⟨hinv, hE0, hs⟩ := h
  set w : ℝ → Fin n → ℝ := fun u => mv Q (x u) with hw
  set Yw : ℕ → Fin n → ℚ := fun i => mvQ Q (Y i) with hYw
  set Mw : ℕ → Fin n → ℚ := fun i => mvQ Q (M i) with hMw
  set Cw : ℕ → Fin n → ℚ := fun i => mvQ Q (C i) with hCw
  have hT : ∀ i < N, T i < T (i + 1) := fun i hi => (hs i hi).1
  have hmono := times_mono hT
  have hwc : ContinuousOn w (Icc (T 0 : ℝ) (T N)) := by
    refine continuousOn_pi.2 fun i => ?_
    simp only [hw, mv]
    exact continuousOn_finsetSum _ fun k _ =>
      continuousOn_const.mul ((continuous_apply k).comp_continuousOn hc)
  have hwd : ∀ t ∈ Ico (T 0 : ℝ) (T N),
      HasDerivWithinAt w (field (Gs P Q fs) p t (w t)) (Ici t) t :=
    fun t ht => solves hinv fs p (hx t ht)
  have hw0 : ODE.en (w (T 0) - toRv (Yw 0)) ≤ E 0 := by
    have e : w (T 0) - toRv (Yw 0) = mv Q (x (T 0) - toRv (Y 0)) := by
      rw [hYw, toRv_mvQ, mv_sub]
    rw [e]
    refine (ODE.en_le_sum _).trans ?_
    have hv : ∀ k, |(x (T 0) - toRv (Y 0)) k| ≤ δ := fun k => by
      have := norm_le_pi_norm (x (T 0) - toRv (Y 0)) k
      rw [Real.norm_eq_abs] at this
      exact this.trans h0
    calc ∑ i, |mv Q (x (T 0) - toRv (Y 0)) i|
        ≤ ∑ i, ∑ k, |(Q i k : ℝ)| * δ := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [mv]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hv k) (abs_nonneg _)
      _ = ((allAbs Q * δ : ℚ) : ℝ) := by
          simp only [allAbs]; push_cast
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
      _ ≤ E 0 := by exact_mod_cast hE0
  have hsub : ∀ i < N, Icc (T i : ℝ) (T (i + 1)) ⊆ Icc (T 0 : ℝ) (T N) := by
    intro i hi
    apply Icc_subset_Icc
    · exact_mod_cast hmono 0 i (by omega) (by omega)
    · exact_mod_cast hmono (i + 1) N (by omega) le_rfl
  have stepAt : ∀ i < N, ODE.en (w (T i) - toRv (Yw i)) ≤ E i →
      (∀ t ∈ Icc (T i : ℝ) (T (i + 1)),
        ODE.en (w t - path (T i) (T (i + 1)) (Yw i) (Mw i) (Cw i) (Yw (i + 1)) t) ≤
          max (E i) (E (i + 1))) ∧
      ODE.en (w (T (i + 1)) - toRv (Yw (i + 1))) ≤ E (i + 1) := fun i hi hstart =>
    step_boundQE (hs i hi) hp (hwc.mono (hsub i hi))
      (fun t ht => hwd t ⟨(hsub i hi ⟨ht.1, ht.2.le⟩).1, lt_of_lt_of_le ht.2
        (hsub i hi ⟨ht.1.trans ht.2.le, le_rfl⟩).2⟩) hstart
  have node : ∀ i ≤ N, ODE.en (w (T i) - toRv (Yw i)) ≤ E i := by
    intro i
    induction i with
    | zero => intro _; exact hw0
    | succ i ih => intro hi; exact (stepAt i (by omega) (ih (by omega))).2
  obtain ⟨i, hi, hti⟩ := cover N hN hT ht.1 ht.2
  have hb := (stepAt i hi (node i hi.le)).1 t hti
  refine limits_of_near hl hi (hT i hi) hti j ?_
  -- Back in the state: `x = P w`, and `P` times the path in `w` is the path in `x`.
  set g := w t - path (T i) (T (i + 1)) (Yw i) (Mw i) (Cw i) (Yw (i + 1)) t with hg
  have hx' : x t = mv P (w t) := (mv_mv hinv (x t)).symm
  have hpath : mv P (path (T i) (T (i + 1)) (Yw i) (Mw i) (Cw i) (Yw (i + 1)) t) =
      path (T i) (T (i + 1)) (Y i) (M i) (C i) (Y (i + 1)) t := by
    rw [hYw, hMw, hCw, path_mvQ, mv_mv hinv]
  have e2 : x t j - path (T i) (T (i + 1)) (Y i) (M i) (C i) (Y (i + 1)) t j = mv P g j := by
    rw [hx', ← hpath, hg, mv_sub]; rfl
  rw [e2]
  have hb' : ODE.en g ≤ ((stepErr E i : ℚ) : ℝ) := by
    simpa only [stepErr, Rat.cast_max] using hb
  simp only [mv]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k, |(P j k : ℝ) * g k| ≤ ∑ k, |(P j k : ℝ)| * ((stepErr E i : ℚ) : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((ODE.abs_le_en g k).trans hb') (abs_nonneg _)
    _ = ((rowAbs P j * stepErr E i : ℚ) : ℝ) := by
        simp only [rowAbs]; push_cast; rw [Finset.sum_mul]

end ODEPath

end Englib
