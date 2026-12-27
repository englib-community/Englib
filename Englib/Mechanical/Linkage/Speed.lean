/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Mechanical.Linkage
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.Instances.Matrix

/-!
# Speeds and accelerations of a planar linkage

A linkage moves with its crank: the joints are a function `X(θ)` of the crank's angle, continuous,
with closed loops and no singular position (`Linkage.exists_periodic`). This module proves that this
motion has a first and a second derivative at every angle, and that they solve linear equations with
the same matrix as the slopes of the loop equations: the classical equations for the velocities and
the accelerations of a mechanism.

Nothing is assumed about the motion but its continuity: the equations are quadratic, so the
difference of two positions solves a linear system exactly, and its matrix tends to the slopes.

## Main definitions

* `Linkage.Form.lin`: how a coordinate changes when `cos θ`, `sin θ` and the joints change.
* `Linkage.Measure.d1`, `Linkage.Measure.d2`: the first and the second derivative of a quantity
  along a motion.
* `Linkage.System.speed`, `Linkage.System.accel`: the derivatives of the joints by the angle.

## Main statements

* `Linkage.hasDerivAt_joints`: **the joints have the velocity `speed`** (per radian of the crank).
* `Linkage.hasDerivAt_speed`: **the velocity has the derivative `accel`**.

## Tags

linkage, velocity, acceleration, kinematics, Jacobian

## Summary

- Contents: velocities and accelerations of a planar mechanism, by the angle of its crank
- Results: **the motion of a mechanism is twice differentiable** where it is not singular, and its
  derivatives solve the velocity and acceleration equations

## Field

ANZSRC 2020 `401702`
-/

@[expose] public section

open Set Matrix Real Filter Topology

namespace Englib

namespace Linkage

variable {n : ℕ}

/-- The change of a coordinate when `cos θ` changes by `c`, `sin θ` by `s` and the joints by `x`. -/
noncomputable def Form.lin (f : Form n) (c s : ℝ) (x : Fin n → ℝ) : ℝ :=
  f.b * c + f.d * s + ∑ i, (f.e i : ℝ) * x i

lemma Form.eval_eq (f : Form n) (c s : ℝ) (x : Fin n → ℝ) :
    f.eval c s x = f.a + f.lin c s x := by
  simp only [Form.eval, Form.lin]; ring

lemma Form.lin_split (f : Form n) (c s : ℝ) (x : Fin n → ℝ) :
    f.lin c s x = ∑ i, (f.e i : ℝ) * x i + f.lin c s 0 := by
  simp [Form.lin]; ring

/-- The first derivative of a quantity by the angle of the crank, when the joints are at `x` and
move with the velocity `v` (per radian). -/
noncomputable def Measure.d1 (c s : ℝ) (x v : Fin n → ℝ) : Measure n → ℝ
  | .lin f => f.lin (-s) c v
  | .dot X₁ Y₁ X₂ Y₂ =>
    (X₁.lin (-s) c v * X₂.eval c s x + X₁.eval c s x * X₂.lin (-s) c v) +
      (Y₁.lin (-s) c v * Y₂.eval c s x + Y₁.eval c s x * Y₂.lin (-s) c v)

/-- The second derivative of a quantity by the angle of the crank, when the joints are at `x` with
the velocity `v` and the acceleration `a`. -/
noncomputable def Measure.d2 (c s : ℝ) (x v a : Fin n → ℝ) : Measure n → ℝ
  | .lin f => f.lin (-c) (-s) a
  | .dot X₁ Y₁ X₂ Y₂ =>
    (X₁.lin (-c) (-s) a * X₂.eval c s x + 2 * (X₁.lin (-s) c v * X₂.lin (-s) c v) +
      X₁.eval c s x * X₂.lin (-c) (-s) a) +
    (Y₁.lin (-c) (-s) a * Y₂.eval c s x + 2 * (Y₁.lin (-s) c v * Y₂.lin (-s) c v) +
      Y₁.eval c s x * Y₂.lin (-c) (-s) a)

lemma Measure.d1_split (m : Measure n) (c s : ℝ) (x v : Fin n → ℝ) :
    m.d1 c s x v = ∑ j, m.slope c s x j * v j + m.d1 c s x 0 := by
  cases m with
  | lin f => exact f.lin_split _ _ _
  | dot X₁ Y₁ X₂ Y₂ =>
    simp only [Measure.d1, Measure.slope]
    rw [X₁.lin_split _ _ v, X₂.lin_split _ _ v, Y₁.lin_split _ _ v, Y₂.lin_split _ _ v]
    have e : ∑ j, (((X₁.e j : ℝ) * X₂.eval c s x + X₂.e j * X₁.eval c s x) +
        (Y₁.e j * Y₂.eval c s x + Y₂.e j * Y₁.eval c s x)) * v j =
        (∑ i, (X₁.e i : ℝ) * v i) * X₂.eval c s x + X₁.eval c s x * ∑ i, (X₂.e i : ℝ) * v i +
          ((∑ i, (Y₁.e i : ℝ) * v i) * Y₂.eval c s x +
            Y₁.eval c s x * ∑ i, (Y₂.e i : ℝ) * v i) := by
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    ring

lemma Measure.d2_split (m : Measure n) (c s : ℝ) (x v a : Fin n → ℝ) :
    m.d2 c s x v a = ∑ j, m.slope c s x j * a j + m.d2 c s x v 0 := by
  cases m with
  | lin f => exact f.lin_split _ _ _
  | dot X₁ Y₁ X₂ Y₂ =>
    simp only [Measure.d2, Measure.slope]
    rw [X₁.lin_split _ _ a, X₂.lin_split _ _ a, Y₁.lin_split _ _ a, Y₂.lin_split _ _ a]
    have e : ∑ j, (((X₁.e j : ℝ) * X₂.eval c s x + X₂.e j * X₁.eval c s x) +
        (Y₁.e j * Y₂.eval c s x + Y₂.e j * Y₁.eval c s x)) * a j =
        (∑ i, (X₁.e i : ℝ) * a i) * X₂.eval c s x + X₁.eval c s x * ∑ i, (X₂.e i : ℝ) * a i +
          ((∑ i, (Y₁.e i : ℝ) * a i) * Y₂.eval c s x +
            Y₁.eval c s x * ∑ i, (Y₂.e i : ℝ) * a i) := by
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    ring

/-! ### Derivatives along a motion -/

section Along

variable {X V : ℝ → Fin n → ℝ} {v a : Fin n → ℝ} {θ : ℝ}

/-- The derivative of a coordinate along a motion of the joints. -/
lemma Form.hasDerivAt (f : Form n) (hX : HasDerivAt X v θ) :
    HasDerivAt (fun t => f.eval (cos t) (sin t) (X t)) (f.lin (-sin θ) (cos θ) v) θ := by
  have h3 : HasDerivAt (fun t => ∑ i, (f.e i : ℝ) * X t i) (∑ i, (f.e i : ℝ) * v i) θ :=
    HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.1 hX i).const_mul _
  have h := ((((hasDerivAt_cos θ).const_mul (f.b : ℝ)).const_add (f.a : ℝ)).add
    ((hasDerivAt_sin θ).const_mul (f.d : ℝ))).add h3
  exact h

/-- The derivative of the velocity of a coordinate. -/
lemma Form.hasDerivAt_lin (f : Form n) (hV : HasDerivAt V a θ) :
    HasDerivAt (fun t => f.lin (-sin t) (cos t) (V t)) (f.lin (-cos θ) (-sin θ) a) θ := by
  have h3 : HasDerivAt (fun t => ∑ i, (f.e i : ℝ) * V t i) (∑ i, (f.e i : ℝ) * a i) θ :=
    HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.1 hV i).const_mul _
  exact (((hasDerivAt_sin θ).neg.const_mul (f.b : ℝ)).add
    ((hasDerivAt_cos θ).const_mul (f.d : ℝ))).add h3

/-- `d1` is the derivative of a quantity along a motion. -/
lemma Measure.hasDerivAt (m : Measure n) (hX : HasDerivAt X v θ) :
    HasDerivAt (fun t => m.value (cos t) (sin t) (X t)) (m.d1 (cos θ) (sin θ) (X θ) v) θ := by
  cases m with
  | lin f => exact f.hasDerivAt hX
  | dot X₁ Y₁ X₂ Y₂ =>
    exact ((X₁.hasDerivAt hX).mul (X₂.hasDerivAt hX)).add
      ((Y₁.hasDerivAt hX).mul (Y₂.hasDerivAt hX))

/-- `d2` is the derivative of `d1` along a motion. -/
lemma Measure.hasDerivAt_d1 (m : Measure n) (hX : HasDerivAt X (V θ) θ)
    (hV : HasDerivAt V a θ) :
    HasDerivAt (fun t => m.d1 (cos t) (sin t) (X t) (V t))
      (m.d2 (cos θ) (sin θ) (X θ) (V θ) a) θ := by
  cases m with
  | lin f => exact f.hasDerivAt_lin hV
  | dot X₁ Y₁ X₂ Y₂ =>
    refine ((((X₁.hasDerivAt_lin hV).mul (X₂.hasDerivAt hX)).add
      ((X₁.hasDerivAt hX).mul (X₂.hasDerivAt_lin hV))).add
      (((Y₁.hasDerivAt_lin hV).mul (Y₂.hasDerivAt hX)).add
        ((Y₁.hasDerivAt hX).mul (Y₂.hasDerivAt_lin hV)))).congr_deriv ?_
    simp only [Measure.d2]
    ring

end Along

/-! ### Solutions of linear equations that tend to a limit -/

/-- Solutions of linear equations tend to the solution of the limit, when its matrix has an
inverse. -/
lemma tendsto_solution {ι : Type} {l : Filter ι} {A : ι → Matrix (Fin n) (Fin n) ℝ}
    {A₀ : Matrix (Fin n) (Fin n) ℝ} (hA : Tendsto A l (𝓝 A₀)) (h0 : A₀.det ≠ 0)
    {d r : ι → Fin n → ℝ} (h : ∀ᶠ i in l, A i *ᵥ d i = r i) {ρ : Fin n → ℝ}
    (hr : Tendsto r l (𝓝 ρ)) : Tendsto d l (𝓝 (A₀⁻¹ *ᵥ ρ)) := by
  have hdet : Tendsto (fun i => (A i).det) l (𝓝 A₀.det) :=
    ((continuous_id.matrix_det).tendsto A₀).comp hA
  have hadj : Tendsto (fun i => (A i).adjugate) l (𝓝 A₀.adjugate) :=
    ((continuous_id.matrix_adjugate).tendsto A₀).comp hA
  have hinv : Tendsto (fun i => (A i)⁻¹) l (𝓝 A₀⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (hdet.inv₀ h0).smul hadj
  have hne : ∀ᶠ i in l, (A i).det ≠ 0 := hdet.eventually_ne h0
  have hmul : Tendsto (fun i => (A i)⁻¹ *ᵥ r i) l (𝓝 (A₀⁻¹ *ᵥ ρ)) := by
    have hc : Continuous fun q : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) => q.1 *ᵥ q.2 :=
      continuous_fst.matrix_mulVec continuous_snd
    exact (hc.tendsto (A₀⁻¹, ρ)).comp (hinv.prodMk_nhds hr)
  refine hmul.congr' ?_
  filter_upwards [h, hne] with i hi hd
  rw [← hi, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hd),
    Matrix.one_mulVec]

/-! ### Velocity and acceleration of the joints -/

namespace System

/-- **The velocity of the joints** per radian of the crank, with the crank at `θ` and the joints at
`x`: the solution of `J v = −∂F/∂θ`, with `J` the slopes of the loop equations `F`. -/
noncomputable def speed (S : System n) (θ : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  (S.jac θ x)⁻¹ *ᵥ fun k => -(S.m k).d1 (cos θ) (sin θ) x 0

/-- **The acceleration of the joints** per radian squared of the crank, with the crank at `θ` and
the joints at `x`. -/
noncomputable def accel (S : System n) (θ : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  (S.jac θ x)⁻¹ *ᵥ fun k => -(S.m k).d2 (cos θ) (sin θ) x (S.speed θ x) 0

end System

variable {S : System n} {v₀ : Fin n → ℝ} {θ : ℝ} {X : ℝ → Fin n → ℝ}

/-- The velocities make every loop equation stay true: their first derivatives are 0. -/
lemma jac_speed {x : Fin n → ℝ} (h : (S.jac θ x).det ≠ 0) :
    S.jac θ x *ᵥ S.speed θ x = fun k => -(S.m k).d1 (cos θ) (sin θ) x 0 := by
  rw [System.speed, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h),
    Matrix.one_mulVec]

lemma jac_accel {x : Fin n → ℝ} (h : (S.jac θ x).det ≠ 0) :
    S.jac θ x *ᵥ S.accel θ x = fun k => -(S.m k).d2 (cos θ) (sin θ) x (S.speed θ x) 0 := by
  rw [System.accel, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h),
    Matrix.one_mulVec]

lemma continuous_slope (m : Measure n) (j : Fin n) :
    Continuous fun q : ℝ × (Fin n → ℝ) => m.slope (cos q.1) (sin q.1) q.2 j := by
  have hf : ∀ f : Form n, Continuous fun q : ℝ × (Fin n → ℝ) => f.eval (cos q.1) (sin q.1) q.2 :=
    fun f => by simp only [Form.eval]; fun_prop
  cases m with
  | lin f => exact continuous_const
  | dot X₁ Y₁ X₂ Y₂ =>
    exact ((continuous_const.mul (hf X₂)).add (continuous_const.mul (hf X₁))).add
      ((continuous_const.mul (hf Y₂)).add (continuous_const.mul (hf Y₁)))

lemma continuous_jac : Continuous fun q : ℝ × (Fin n → ℝ) => S.jac q.1 q.2 :=
  continuous_matrix fun k j => continuous_slope (S.m k) j

/-- **The joints have a velocity**: along a continuous motion with closed loops, at an angle where
the position is not singular, the joints have the derivative `System.speed` by the angle. -/
theorem hasDerivAt_joints (hX : ContinuousAt X θ)
    (hc : ∀ᶠ η in 𝓝 θ, S.ClosesAt (fun _ => v₀) η (X η))
    (hJ : (S.jac θ (X θ)).det ≠ 0) : HasDerivAt X (S.speed θ (X θ)) θ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hθ : S.ClosesAt (fun _ => v₀) θ (X θ) := hc.self_of_nhds
  -- The matrix of the slopes between the two positions.
  have hA : Tendsto (fun η => S.jac η (fun i => (X η i + X θ i) / 2)) (𝓝[≠] θ)
      (𝓝 (S.jac θ (X θ))) := by
    have h1 : ContinuousAt (fun η => ((η, fun i => (X η i + X θ i) / 2) : ℝ × (Fin n → ℝ))) θ := by
      refine continuousAt_id.prodMk (continuousAt_pi.2 fun i => ?_)
      exact ((continuousAt_pi.1 hX i).add continuousAt_const).div_const 2
    have h2 := (continuous_jac (S := S)).continuousAt.comp h1
    have e : (fun i => (X θ i + X θ i) / 2) = X θ := by funext i; ring
    simp only [ContinuousAt, Function.comp, e] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine tendsto_solution hA hJ (r := fun η k =>
    -slope (fun t => (S.m k).value (cos t) (sin t) (X θ)) θ η) ?_ ?_
  · filter_upwards [hc.filter_mono nhdsWithin_le_nhds] with η hη
    funext k
    have h1 := (S.m k).value_sub (cos η) (sin η) (X η) (X θ)
    have h2 : (S.jac η (fun i => (X η i + X θ i) / 2) *ᵥ slope X θ η) k =
        (η - θ)⁻¹ * ∑ j, (S.m k).slope (cos η) (sin η) (fun i => (X η i + X θ i) / 2) j *
          (X η j - X θ j) := by
      rw [Finset.mul_sum]
      simp only [Matrix.mulVec, dotProduct, slope_def_module, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => by
        change S.jac η _ k j * _ = _
        simp only [System.jac, System.slopes]
        ring
    rw [h2, ← h1, hη k, slope_def_field, hθ k]
    ring
  · refine tendsto_pi_nhds.2 fun k => Tendsto.neg ?_
    exact hasDerivAt_iff_tendsto_slope.1
      ((S.m k).hasDerivAt (hasDerivAt_const θ (X θ)))

/-- **The velocity has a derivative**: the acceleration `System.accel`. -/
theorem hasDerivAt_speed (hX : ContinuousAt X θ)
    (hc : ∀ᶠ η in 𝓝 θ, S.ClosesAt (fun _ => v₀) η (X η))
    (hJ : ∀ᶠ η in 𝓝 θ, (S.jac η (X η)).det ≠ 0) :
    HasDerivAt (fun η => S.speed η (X η)) (S.accel θ (X θ)) θ := by
  have hJ0 := hJ.self_of_nhds
  have hd := hasDerivAt_joints hX hc hJ0
  rw [hasDerivAt_iff_tendsto_slope]
  have hA : Tendsto (fun η => S.jac η (X η)) (𝓝[≠] θ) (𝓝 (S.jac θ (X θ))) := by
    have h2 := (continuous_jac (S := S)).continuousAt.comp (continuousAt_id.prodMk hX)
    exact Tendsto.mono_left h2 nhdsWithin_le_nhds
  set v := S.speed θ (X θ) with hv
  have zero : ∀ {η : ℝ} (k : Fin n), (S.jac η (X η)).det ≠ 0 →
      (S.m k).d1 (cos η) (sin η) (X η) (S.speed η (X η)) = 0 := by
    intro η k h
    have h1 := congrFun (jac_speed h) k
    rw [Measure.d1_split]
    simp only [Matrix.mulVec, dotProduct, System.jac, System.slopes] at h1
    linarith
  refine tendsto_solution hA hJ0 (r := fun η k =>
    -slope (fun t => (S.m k).d1 (cos t) (sin t) (X t) v) θ η) ?_ ?_
  · filter_upwards [hJ.filter_mono nhdsWithin_le_nhds] with η hη
    funext k
    have h1 := zero k hη
    have h0 := zero k hJ0
    rw [← hv] at h0
    have h2 : (S.jac η (X η) *ᵥ slope (fun η => S.speed η (X η)) θ η) k =
        (η - θ)⁻¹ * (∑ j, (S.m k).slope (cos η) (sin η) (X η) j * S.speed η (X η) j -
          ∑ j, (S.m k).slope (cos η) (sin η) (X η) j * v j) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      simp only [Matrix.mulVec, dotProduct, slope_def_module, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => by
        change S.jac η _ k j * _ = _
        simp only [System.jac, System.slopes]
        ring
    rw [h2, slope_def_field, h0]
    rw [Measure.d1_split] at h1
    rw [Measure.d1_split (S.m k) _ _ (X η) v]
    have h3 : ∑ j, (S.m k).slope (cos η) (sin η) (X η) j * S.speed η (X η) j =
        -(S.m k).d1 (cos η) (sin η) (X η) 0 := by linarith
    rw [h3]
    ring
  · refine tendsto_pi_nhds.2 fun k => Tendsto.neg ?_
    exact hasDerivAt_iff_tendsto_slope.1
      ((S.m k).hasDerivAt_d1 (V := fun _ => v) hd (hasDerivAt_const θ v))

end Linkage

end Englib
