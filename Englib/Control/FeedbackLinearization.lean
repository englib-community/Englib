/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Dynamics.Lyapunov.Continuous
public import Englib.Core.Dynamics.Lyapunov.SOS

/-!
# Feedback linearization: a nonlinear system made exactly linear

Many machines are nonlinear in a known way: a pendulum's gravity torque `sin θ` (or its
polynomial model), a robot arm's coupling, a tank whose outflow grows with the level. A
feedback can cancel the nonlinearity: for `ẋ = f(x) + g(x) u` (polynomial `f`, `g`), choose
the command `u = α(x) + β(x) v` and new coordinates `z = T(x)` such that

`ż = A z + B v` **exactly**, for every motion and every new input `v`.

Then the linear theory applies to `z`: with `v = K z` and a Lyapunov certificate for
`A + B K`, `z(t) = T(x(t))` decays exponentially. This is input-state linearization
(Slotine and Li, chapter 6).

The condition is a polynomial identity, checked exactly: for each coordinate `l`,

`∇T_l(x) · (f(x) + g(x) (α(x) + β(x) v)) = Σ_{l'} A_{l l'} T_{l'}(x) + Σ_k B_{l k} v_k`

as polynomials in `x` and `v` (the new inputs are the variables `x_n, …, x_{n+m−1}`).

## Main definitions

* `LinearizingFeedback n m r`: `f`, `g`, `α`, `β`, `T`, `A`, `B`.
* `LinearizingFeedback.Valid`: the identity above, and every polynomial in the state variables
  only (decidable).

## Main statements

* `MvPoly.ev_congr`: a polynomial depends only on its variables.
* `LinearizingFeedback.Valid.hasDerivAt`: along every motion,
  `d/dt T(x(t)) = A T(x(t)) + B v(t)`.
* `LinearizingFeedback.Valid.decay`: with `v = K T(x)` and a Lyapunov certificate of
  `A + B K`, `V(T(x(t))) ≤ e^{−2α(t−s)} V(T(x(s)))`.

## Implementation notes

The identity holds for all `x`, so it is global; but a feedback with a `β` that vanishes
somewhere, or coordinates `T` that are not invertible, may need large commands or leave part of
the state unobserved by `z`. The theorems are about `z = T(x)`; that `T` determines `x` is a
separate claim. Polynomial models only (a `sin` must be replaced by a polynomial with a stated
error, which then enters as a disturbance).

## References

* J.-J. E. Slotine and W. Li, *Applied nonlinear control*, Prentice Hall, 1991, chapter 6.

## Tags

feedback linearization, nonlinear control, exact linearization, computed torque, polynomial

## Summary

- Contents: feedback linearization of a polynomial system `ẋ = f(x) + g(x) u`: a feedback `u = α(x)
  + β(x) v` and coordinates `z = T(x)` (Slotine and Li)
- Results: **along every motion, `ż = A z + B v` exactly** (a polynomial identity); with `v = K z`
  and a Lyapunov certificate of `A + B K`, **`z(t)` decays exponentially**

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

open Finset Matrix

namespace Englib

namespace MvPoly

/-- A monomial depends only on its first `e.length` variables. -/
lemma mono_congr : ∀ (e : List ℕ) {y z : ℕ → ℝ}, (∀ i < e.length, y i = z i) →
    mono e y = mono e z
  | [], _, _, _ => rfl
  | k :: e, y, z, h => by
    simp only [mono]
    rw [h 0 (by simp), mono_congr e (y := fun i => y (i + 1)) (z := fun i => z (i + 1))
      fun i hi => h (i + 1) (by simpa using hi)]

/-- Differentiating a monomial keeps its number of exponents. -/
lemma length_dmono : ∀ (i : ℕ) (e : List ℕ), (dmono i e).2.length = e.length
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, _ :: _ => rfl
  | i + 1, _ :: e => by simp [dmono, length_dmono i e]

/-- **A polynomial depends only on its variables**: if `y` and `z` agree below `maxLen p`, then
`p(y) = p(z)`. -/
lemma ev_congr (p : MvPoly) {y z : ℕ → ℝ} (h : ∀ i < maxLen p, y i = z i) : ev p y = ev p z := by
  simp only [ev]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  rw [mono_congr t.2 fun i hi => h i (lt_of_lt_of_le hi (length_le_maxLen p t ht))]

/-- The same for a partial derivative of `p`. -/
lemma ev_pd_congr (i : ℕ) (p : MvPoly) {y z : ℕ → ℝ} (h : ∀ j < maxLen p, y j = z j) :
    ev (pd i p) y = ev (pd i p) z := by
  simp only [ev, pd, List.map_map]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  simp only [Function.comp_apply]
  rw [mono_congr _ fun j hj => h j (lt_of_lt_of_le (by rwa [length_dmono] at hj)
    (length_le_maxLen p t ht))]

/-- The variable `x_i` as a polynomial. -/
def var (i : ℕ) : MvPoly := [(1, unitExp i 1)]

@[simp] lemma ev_var (i : ℕ) (x : ℕ → ℝ) : ev (var i) x = x i := by
  simp [var, ev, mono_unitExp]

end MvPoly

open MvPoly

/-- A polynomial system `ẋ = f(x) + g(x) u` with `n` states and `m` commands, a feedback
`u = α(x) + β(x) v` and `r` new coordinates `z = T(x)`, claimed to give `ż = A z + B v`. -/
structure LinearizingFeedback (n m r : ℕ) where
  /-- The drift `f`, one polynomial per state. -/
  f : Fin n → MvPoly
  /-- The input fields: `g i j` multiplies command `j` in the equation of state `i`. -/
  g : Fin n → Fin m → MvPoly
  /-- The cancelling part of the feedback. -/
  α : Fin m → MvPoly
  /-- The scaling of the new input. -/
  β : Fin m → Fin m → MvPoly
  /-- The new coordinates. -/
  T : Fin r → MvPoly
  /-- The linear dynamics claimed for `z`. -/
  A : Matrix (Fin r) (Fin r) ℚ
  /-- The input matrix claimed for `z`. -/
  B : Matrix (Fin r) (Fin m) ℚ

namespace LinearizingFeedback

variable {n m r : ℕ} (c : LinearizingFeedback n m r)

/-- Command `j` of the feedback, a polynomial in `x` and the new inputs `v_k = x_{n+k}`. -/
def command (j : Fin m) : MvPoly :=
  add (c.α j) ((List.finRange m).flatMap fun k => mul (c.β j k) (var (n + k.val)))

/-- The closed-loop field of state `i`: `f_i + Σ_j g_ij · command_j`. -/
def field (i : Fin n) : MvPoly :=
  add (c.f i) ((List.finRange m).flatMap fun j => mul (c.g i j) (c.command j))

/-- The claimed derivative of coordinate `l`: `Σ A_{l l'} T_{l'} + Σ B_{l k} v_k`. -/
def target (l : Fin r) : MvPoly :=
  add ((List.finRange r).flatMap fun l' => smul (c.A l l') (c.T l'))
    ((List.finRange m).flatMap fun k => smul (c.B l k) (var (n + k.val)))

/-- Validity: every polynomial of the system, the feedback and the coordinates uses only the
state variables, and `∇T_l · field = target_l` as polynomials, for every `l`. -/
def Valid : Prop :=
  (∀ i, maxLen (c.f i) ≤ n) ∧ (∀ i j, maxLen (c.g i j) ≤ n) ∧ (∀ j, maxLen (c.α j) ≤ n) ∧
    (∀ j k, maxLen (c.β j k) ≤ n) ∧ (∀ l, maxLen (c.T l) ≤ n) ∧
    ∀ l, eqv (lie (c.T l) c.field) (c.target l) = true

instance : Decidable c.Valid := by unfold Valid; infer_instance

/-- The point `(x, v)`: the states, then the new inputs, then zeros. -/
noncomputable def joint (x : Fin n → ℝ) (v : Fin m → ℝ) : ℕ → ℝ :=
  fun i => if h : i < n then x ⟨i, h⟩ else if h' : i - n < m then v ⟨i - n, h'⟩ else 0

lemma joint_lt {x : Fin n → ℝ} {v : Fin m → ℝ} {i : ℕ} (h : i < n) :
    joint x v i = env x i := by
  simp [joint, env, h]

lemma joint_var (x : Fin n → ℝ) (v : Fin m → ℝ) (k : Fin m) :
    joint x v (n + k.val) = v k := by
  simp [joint]

variable {c}

/-- On the joint point, a polynomial in the state variables takes its value at `x`. -/
lemma ev_joint {p : MvPoly} (hp : maxLen p ≤ n) (x : Fin n → ℝ) (v : Fin m → ℝ) :
    ev p (joint x v) = ev p (env x) :=
  ev_congr p fun _ hi => joint_lt (lt_of_lt_of_le hi hp)

/-- The command on the joint point: `α(x) + Σ_k β_k(x) v_k`. -/
lemma ev_command (h : c.Valid) (x : Fin n → ℝ) (v : Fin m → ℝ) (j : Fin m) :
    ev (c.command j) (joint x v) =
      ev (c.α j) (env x) + ∑ k, ev (c.β j k) (env x) * v k := by
  simp only [command, ev_add, ev_flatMap, ev_mul, ev_var, joint_var, ← Fin.sum_univ_def,
    ev_joint (h.2.2.1 j), fun k => ev_joint (h.2.2.2.1 j k) x v]

/-- **The coordinates move linearly**: along every motion of `ẋ = f(x) + g(x) u` under
`u = α(x) + β(x) v(t)`, `d/dt T(x(t)) = A T(x(t)) + B v(t)`. -/
theorem Valid.hasDerivAt (h : c.Valid) {x : ℝ → Fin n → ℝ} {v : ℝ → Fin m → ℝ} {t : ℝ}
    (hx : HasDerivAt x (fun i => ev (c.f i) (env (x t)) + ∑ j, ev (c.g i j) (env (x t)) *
      (ev (c.α j) (env (x t)) + ∑ k, ev (c.β j k) (env (x t)) * v t k)) t) :
    HasDerivAt (fun s l => ev (c.T l) (env (x s)))
      ((c.A.map (↑)) *ᵥ (fun l => ev (c.T l) (env (x t))) + (c.B.map (↑)) *ᵥ v t) t := by
  refine hasDerivAt_pi.2 fun l => ?_
  set y' : ℕ → ℝ := fun i => if hi : i < n then
    ev (c.field ⟨i, hi⟩) (joint (x t) (v t)) else 0
  have hy : ∀ i, HasDerivAt (fun s => env (x s) i) (y' i) t := fun i => by
    by_cases hi : i < n
    · have := hasDerivAt_pi.1 hx ⟨i, hi⟩
      simp only [env, hi, dite_true, y']
      convert this using 1
      simp only [field, ev_add, ev_flatMap, ev_mul, ← Fin.sum_univ_def, ev_command h,
        ev_joint (h.1 _), fun j => ev_joint (h.2.1 ⟨i, hi⟩ j) (x t) (v t)]
    · simpa [env, y', hi] using hasDerivAt_const t (0 : ℝ)
  refine (hasDerivAt_ev (c.T l) (h.2.2.2.2.1 l) hy).congr_deriv ?_
  have key := ev_eq_of_eqv (h.2.2.2.2.2 l) (joint (x t) (v t))
  rw [ev_lie] at key
  rw [← Fin.sum_univ_eq_sum_range (fun i => ev (pd i (c.T l)) (env (x t)) * y' i)]
  have hl : ∀ i : Fin n, ev (pd i.val (c.T l)) (env (x t)) * y' i =
      ev (pd i.val (c.T l)) (joint (x t) (v t)) * ev (c.field i) (joint (x t) (v t)) :=
    fun i => by
      have e1 : ev (pd i.val (c.T l)) (env (x t)) =
          ev (pd i.val (c.T l)) (joint (x t) (v t)) :=
        ev_pd_congr _ _ fun j hj => (joint_lt (lt_of_lt_of_le hj (h.2.2.2.2.1 l))).symm
      have e2 : y' i = ev (c.field i) (joint (x t) (v t)) := by simp [y', i.isLt]
      rw [e1, e2]
  rw [Fintype.sum_congr _ _ hl, key]
  simp only [target, ev_add, ev_flatMap, ev_smul, ev_var, joint_var, ← Fin.sum_univ_def,
    fun l' => ev_joint (h.2.2.2.2.1 l') (x t) (v t), Pi.add_apply, mulVec, dotProduct,
    Matrix.map_apply]

/-- **Linear control of the new coordinates**: with `v = K z` and a Lyapunov certificate of
`A + B K` (over `ℚ`), along every motion of the nonlinear system under
`u = α(x) + β(x) K T(x)`, the coordinates `z(t) = T(x(t))` decay:
`V(z(t)) ≤ e^{−2α(t−s)} V(z(s))` for `s ≤ t`. -/
theorem Valid.decay (h : c.Valid) {K : Matrix (Fin m) (Fin r) ℚ}
    {L : StateSpace.CTLyapunovCert (Fin r) ℚ}
    (hL : L.Valid (c.A + c.B * K)) {x : ℝ → Fin n → ℝ}
    (hx : ∀ t, HasDerivAt x (fun i => ev (c.f i) (env (x t)) + ∑ j, ev (c.g i j) (env (x t)) *
      (ev (c.α j) (env (x t)) + ∑ k, ev (c.β j k) (env (x t)) *
        ((K.map (↑)) *ᵥ (fun l => ev (c.T l) (env (x t)))) k)) t)
    {s t : ℝ} (hst : s ≤ t) :
    quadForm (L.P.map (↑)) (fun l => ev (c.T l) (env (x t))) ≤
      Real.exp (-(2 * (L.alpha : ℝ)) * (t - s)) *
        quadForm (L.P.map (↑)) (fun l => ev (c.T l) (env (x s))) := by
  set z : ℝ → Fin r → ℝ := fun t l => ev (c.T l) (env (x t))
  have hz : ∀ t, HasDerivAt z (((c.A + c.B * K).map (Rat.cast : ℚ → ℝ)) *ᵥ z t) t := fun t => by
    have := h.hasDerivAt (v := fun t => (K.map (↑)) *ᵥ z t) (hx t)
    convert this using 1
    have hm : (c.B * K).map (Rat.cast : ℚ → ℝ) = c.B.map (↑) * K.map (↑) :=
      Matrix.map_mul (f := Rat.castHom ℝ)
    rw [Matrix.map_add _ Rat.cast_add, hm, add_mulVec, mulVec_mulVec]
  exact hL.map_rat.decay hz hst

end LinearizingFeedback

end Englib
