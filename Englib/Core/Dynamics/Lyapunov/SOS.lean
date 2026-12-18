/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Dynamics.Lyapunov.SOS.Defs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Englib.Core.MatQ
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Englib.Core.Poly.Multi

/-!
# Polynomial Lyapunov functions by sums of squares

For a **polynomial** system `ẋ = f(x)` (each `fⱼ` a polynomial in `x₀, …, x_{n−1}` with
fraction coefficients), a quadratic `V` is often not enough: a polynomial `V` of higher
degree is. A **sum-of-squares (SOS) certificate** gives the polynomial `V`, constants `ε > 0`
and `α ≥ 0`, and two Gram factorisations with nonnegative diagonals:

* `V(x) − ε |x|² = z₁(x)ᵀ Q₁ z₁(x)` with `Q₁ = L₁ D₁ L₁ᵀ`, so `V(x) ≥ ε |x|²`;
* `−∇V(x) · f(x) − 2α V(x) = z₂(x)ᵀ Q₂ z₂(x)` with `Q₂ = L₂ D₂ L₂ᵀ`, so `V̇ ≤ −2α V`,

where `z₁`, `z₂` are lists of monomials. Both identities are checked coefficient by
coefficient (`MvPoly.eqv`), exactly. Then along every motion `V(x(t)) ≤ e^{−2αt} V(x(0))`,
so `|x(t)|² ≤ e^{−2αt} V(x(0)) / ε`: with `α = 0` every state stays bounded by the start,
with `α > 0` every state goes to `0` exponentially.

## Main definitions

* `SOSLyapunovCert`, `SOSLyapunovCert.Valid` (decidable).
* `MvPoly.lie V f`: the polynomial `∇V · f`; `MvPoly.sqNorm n`: `|x|²`.
* `MvPoly.env v`: a point `v : Fin n → ℝ` seen as `ℕ → ℝ` (zero beyond `n`).

## Main statements

* `SOSLyapunovCert.Valid.lower`, `SOSLyapunovCert.Valid.lie_le`: the two inequalities.
* `SOSLyapunovCert.Valid.decay`, `Valid.sq_le` (`x(t)ᵢ² ≤ e^{−2αt} V(x(0)) / ε`),
  `Valid.tendsto_zero` (when `α > 0`).

## Implementation notes

Global claims only: the inequalities hold for every `x`, and motions are defined for every
time `t` (no finite escape is assumed; a motion that exists only for a while is not
covered). The search for `V` and the Gram matrices is a semidefinite program, done by an
untrusted solver; Lean only checks the identities and the signs.

## References

* [P. A. Parrilo, *Structured semidefinite programs and semialgebraic geometry methods in
  robustness and optimization*][parrilo2000]

## Tags

sum of squares, SOS, polynomial Lyapunov function, nonlinear system, Gram matrix, certificate

## Summary

- Contents: polynomial Lyapunov functions for `ẋ = f(x)` with `f` polynomial, by sums of squares
  (`V`, `ε`, `α`, two Gram forms)
- Results: `V(x(t)) ≤ e^{−2αt} V(x(0))` along every motion, **a bound on every state** `x(t)ᵢ² ≤
  e^{−2αt} V(x(0))/ε`, **convergence to 0** when `α > 0`; with a level `c` and a multiplier
  (`SOSRegionCert`), the same for **every motion that starts in the region** `V < c` (a region of
  attraction; comparison lemma)
-/

@[expose] public section

open Finset Filter Topology Matrix

namespace Englib

namespace MvPoly

/-- The point `v : Fin n → ℝ` as `ℕ → ℝ`, zero beyond `n`. -/
noncomputable def env {n : ℕ} (v : Fin n → ℝ) : ℕ → ℝ :=
  fun i => if h : i < n then v ⟨i, h⟩ else 0

lemma mono_unitExp : ∀ (i k : ℕ) (x : ℕ → ℝ), mono (unitExp i k) x = x i ^ k
  | 0, k, x => by simp [unitExp, mono]
  | i + 1, k, x => by
    have := mono_unitExp i k (fun j => x (j + 1))
    simp only [unitExp, List.replicate_succ, List.cons_append, mono, pow_zero, one_mul] at this ⊢
    exact this

lemma ev_sqNorm {n : ℕ} (v : Fin n → ℝ) : ev (sqNorm n) (env v) = ∑ i, v i ^ 2 := by
  simp only [sqNorm, ev_map, mono_unitExp, Rat.cast_one, one_mul, ← Fin.sum_univ_def, env]
  exact sum_congr rfl fun i _ => by simp

lemma ev_lie {n : ℕ} (V : MvPoly) (f : Fin n → MvPoly) (x : ℕ → ℝ) :
    ev (lie V f) x = ∑ i : Fin n, ev (pd i.val V) x * ev (f i) x := by
  simp only [lie, ev_flatMap, ev_mul, ← Fin.sum_univ_def]

/-- **Derivative of `V` along a motion** of `ẋ = f(x)`: `d/dt V(x(t)) = (∇V · f)(x(t))`. -/
theorem hasDerivAt_lie {n : ℕ} (V : MvPoly) (f : Fin n → MvPoly) {x : ℝ → Fin n → ℝ}
    {t : ℝ} (hx : HasDerivAt x (fun j => ev (f j) (env (x t))) t) :
    HasDerivAt (fun s => ev V (env (x s))) (ev (lie V f) (env (x t))) t := by
  set N := max n (maxLen V)
  set y' : ℕ → ℝ := fun i => if h : i < n then ev (f ⟨i, h⟩) (env (x t)) else 0
  have hy : ∀ i, HasDerivAt (fun s => env (x s) i) (y' i) t := fun i => by
    by_cases h : i < n
    · simpa [env, y', h] using hasDerivAt_pi.1 hx ⟨i, h⟩
    · simpa [env, y', h] using hasDerivAt_const t (0 : ℝ)
  refine (hasDerivAt_ev V (le_max_right n _) hy).congr_deriv ?_
  rw [ev_lie, ← sum_range_add_sum_Ico _ (le_max_left n (maxLen V))]
  have hz : ∑ i ∈ Ico n N, ev (pd i V) (env (x t)) * y' i = 0 :=
    sum_eq_zero fun i hi => by simp [y', not_lt.2 (mem_Ico.1 hi).1]
  rw [hz, add_zero, ← Fin.sum_univ_eq_sum_range (fun i => ev (pd i V) (env (x t)) * y' i)]
  exact sum_congr rfl fun i _ => by simp [y']

end MvPoly

open MvPoly

/-- An SOS Lyapunov certificate for a polynomial system in `n` variables, with Gram
bases of `m₁` and `m₂` monomials (see the module docstring). -/
structure SOSLyapunovCert (n m₁ m₂ : ℕ) where
  /-- The Lyapunov function, a polynomial. -/
  V : MvPoly
  /-- Lower bound: `V(x) ≥ ε |x|²`. -/
  eps : ℚ
  /-- Decay rate: `V̇ ≤ −2α V` (`α = 0` allowed). -/
  alpha : ℚ
  /-- Monomials of the first Gram form. -/
  z₁ : Fin m₁ → List ℕ
  /-- Factor of `Q₁`. -/
  L₁ : Matrix (Fin m₁) (Fin m₁) ℚ
  /-- Diagonal of `Q₁ = L₁ diag(D₁) L₁ᵀ`. -/
  D₁ : Fin m₁ → ℚ
  /-- Monomials of the second Gram form. -/
  z₂ : Fin m₂ → List ℕ
  /-- Factor of `Q₂`. -/
  L₂ : Matrix (Fin m₂) (Fin m₂) ℚ
  /-- Diagonal of `Q₂ = L₂ diag(D₂) L₂ᵀ`. -/
  D₂ : Fin m₂ → ℚ

namespace SOSLyapunovCert

variable {n m₁ m₂ : ℕ}

/-- The polynomial `V − ε |x|²`. -/
def lowerPoly (c : SOSLyapunovCert n m₁ m₂) : MvPoly := add c.V (smul (-c.eps) (sqNorm n))

/-- The polynomial `−∇V · f − 2α V`. -/
def decayPoly (f : Fin n → MvPoly) (c : SOSLyapunovCert n m₁ m₂) : MvPoly :=
  add (smul (-1) (lie c.V f)) (smul (-2 * c.alpha) c.V)

/-- Validity of an SOS Lyapunov certificate for `ẋ = f(x)`. -/
def Valid (f : Fin n → MvPoly) (c : SOSLyapunovCert n m₁ m₂) : Prop :=
  0 < c.eps ∧ 0 ≤ c.alpha ∧ (∀ i, 0 ≤ c.D₁ i) ∧ (∀ i, 0 ≤ c.D₂ i) ∧
    eqv c.lowerPoly (gram c.z₁ (c.L₁ * diagonal c.D₁ * c.L₁ᵀ)) = true ∧
    eqv (c.decayPoly f) (gram c.z₂ (c.L₂ * diagonal c.D₂ * c.L₂ᵀ)) = true

instance (f : Fin n → MvPoly) (c : SOSLyapunovCert n m₁ m₂) : Decidable (c.Valid f) :=
  by unfold Valid; infer_instance

variable {f : Fin n → MvPoly} {c : SOSLyapunovCert n m₁ m₂}

/-- A Gram polynomial with an `LDLᵀ` matrix and `D ≥ 0` is nonnegative everywhere. -/
lemma ev_gram_nonneg {m : ℕ} (z : Fin m → List ℕ) (L : Matrix (Fin m) (Fin m) ℚ)
    (D : Fin m → ℚ) (hD : ∀ i, 0 ≤ D i) (x : ℕ → ℝ) :
    0 ≤ ev (gram z (L * diagonal D * Lᵀ)) x := by
  rw [ev_gram]
  exact (PSDCert.map_rat (K := ℝ) (M := L * diagonal D * Lᵀ) ⟨rfl, hD⟩).nonneg _

/-- `ε |x|² ≤ V(x)`. -/
theorem Valid.lower (h : c.Valid f) (v : Fin n → ℝ) :
    c.eps * ∑ i, v i ^ 2 ≤ ev c.V (env v) := by
  have := ev_gram_nonneg c.z₁ c.L₁ c.D₁ h.2.2.1 (env v)
  rw [← ev_eq_of_eqv h.2.2.2.2.1, lowerPoly, ev_add, ev_smul, ev_sqNorm] at this
  push_cast at this
  linarith

/-- `0 ≤ V(x)`. -/
theorem Valid.nonneg (h : c.Valid f) (v : Fin n → ℝ) : 0 ≤ ev c.V (env v) :=
  le_trans (mul_nonneg (by exact_mod_cast h.1.le) (sum_nonneg fun i _ => sq_nonneg _))
    (h.lower v)

/-- **The Lyapunov inequality**: `(∇V · f)(x) ≤ −2α V(x)` at every `x`. -/
theorem Valid.lie_le (h : c.Valid f) (x : ℕ → ℝ) :
    ev (lie c.V f) x ≤ -(2 * c.alpha) * ev c.V x := by
  have := ev_gram_nonneg c.z₂ c.L₂ c.D₂ h.2.2.2.1 x
  rw [← ev_eq_of_eqv h.2.2.2.2.2, decayPoly, ev_add, ev_smul, ev_smul] at this
  push_cast at this
  linarith

/-- **Decay along every motion**: if `ẋ(t) = f(x(t))` for every `t`, then
`V(x(t)) ≤ e^{−2αt} V(x(0))` for `t ≥ 0`. -/
theorem Valid.decay (h : c.Valid f) {x : ℝ → Fin n → ℝ}
    (hx : ∀ t, HasDerivAt x (fun j => ev (f j) (env (x t))) t) {t : ℝ} (ht : 0 ≤ t) :
    ev c.V (env (x t)) ≤ Real.exp (-(2 * c.alpha) * t) * ev c.V (env (x 0)) := by
  set a : ℝ := 2 * c.alpha
  set g := fun r => Real.exp (r * a) * ev c.V (env (x r))
  have hg : ∀ r, HasDerivAt g (Real.exp (r * a) * a * ev c.V (env (x r)) +
      Real.exp (r * a) * ev (lie c.V f) (env (x r))) r :=
    fun r => ((hasDerivAt_mul_const a).exp).mul (hasDerivAt_lie c.V f (hx r))
  have hanti : Antitone g :=
    antitone_of_hasDerivAt_nonpos hg fun r => by
      have hd := h.lie_le (env (x r))
      have he := Real.exp_pos (r * a)
      simp only [Pi.zero_apply, a] at hd ⊢
      nlinarith [mul_le_mul_of_nonneg_left hd he.le]
  have := hanti ht
  simp only [g, zero_mul, Real.exp_zero, one_mul] at this
  rw [show -(2 * (c.alpha : ℝ)) * t = -(t * a) by simp only [a]; ring, Real.exp_neg,
    ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact this

/-- **Bound on every state**: under the same conditions,
`x(t)ᵢ² ≤ e^{−2αt} V(x(0)) / ε` for `t ≥ 0` (with `α = 0`: `x(t)ᵢ² ≤ V(x(0)) / ε`). -/
theorem Valid.sq_le (h : c.Valid f) {x : ℝ → Fin n → ℝ}
    (hx : ∀ t, HasDerivAt x (fun j => ev (f j) (env (x t))) t) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin n) :
    x t i ^ 2 ≤ Real.exp (-(2 * c.alpha) * t) * ev c.V (env (x 0)) / c.eps := by
  have he : (0 : ℝ) < c.eps := by exact_mod_cast h.1
  have hi : x t i ^ 2 ≤ ∑ j, x t j ^ 2 :=
    single_le_sum (f := fun j => x t j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
  rw [le_div_iff₀ he]
  calc x t i ^ 2 * c.eps ≤ c.eps * ∑ j, x t j ^ 2 := by nlinarith
    _ ≤ ev c.V (env (x t)) := h.lower _
    _ ≤ _ := h.decay hx ht

/-- **Convergence** when `α > 0`: every state goes to `0`. -/
theorem Valid.tendsto_zero (h : c.Valid f) (ha : 0 < c.alpha) {x : ℝ → Fin n → ℝ}
    (hx : ∀ t, HasDerivAt x (fun j => ev (f j) (env (x t))) t) (i : Fin n) :
    Tendsto (fun t => x t i) atTop (𝓝 0) := by
  set C := ev c.V (env (x 0)) / c.eps
  have ha' : (0 : ℝ) < c.alpha := by exact_mod_cast ha
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(2 * (c.alpha : ℝ)) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  have hC : Tendsto (fun t : ℝ => Real.exp (-(2 * (c.alpha : ℝ)) * t) * C) atTop (𝓝 0) := by
    simpa using hexp.mul_const C
  have hsq : Tendsto (fun t => x t i ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC
      (Eventually.of_forall fun t => sq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := h.sq_le hx ht i
    simp only [C]
    linarith [this, show Real.exp (-(2 * (c.alpha : ℝ)) * t) * ev c.V (env (x 0)) / c.eps =
      Real.exp (-(2 * (c.alpha : ℝ)) * t) * (ev c.V (env (x 0)) / c.eps) by ring]
  have habs : Tendsto (fun t => |x t i|) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq_eq_abs] using hsq.sqrt
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 habs

end SOSLyapunovCert

/-- A **region-of-attraction** certificate for a polynomial system: the Lyapunov function
`V`, a level `c` and a multiplier `s(x) = z₃ᵀ Q₃ z₃ ≥ 0` with
`V − ε|x|² = z₁ᵀ Q₁ z₁` and `−∇V·f − 2αV − s·(c − V) = z₂ᵀ Q₂ z₂`. Then `V̇ ≤ −2αV`
wherever `V ≤ c` (S-procedure), and every motion that starts with `V < c` stays there and
decays. -/
structure SOSRegionCert (n m₁ m₂ m₃ : ℕ) where
  /-- The Lyapunov function, a polynomial. -/
  V : MvPoly
  /-- Lower bound: `V(x) ≥ ε |x|²`. -/
  eps : ℚ
  /-- Decay rate inside the region: `V̇ ≤ −2α V` (`α = 0` allowed). -/
  alpha : ℚ
  /-- The level `c`: the region is `V(x) < c`. -/
  level : ℚ
  /-- Monomials of the first Gram form. -/
  z₁ : Fin m₁ → List ℕ
  /-- Factor of `Q₁`. -/
  L₁ : Matrix (Fin m₁) (Fin m₁) ℚ
  /-- Diagonal of `Q₁`. -/
  D₁ : Fin m₁ → ℚ
  /-- Monomials of the second Gram form. -/
  z₂ : Fin m₂ → List ℕ
  /-- Factor of `Q₂`. -/
  L₂ : Matrix (Fin m₂) (Fin m₂) ℚ
  /-- Diagonal of `Q₂`. -/
  D₂ : Fin m₂ → ℚ
  /-- Monomials of the multiplier. -/
  z₃ : Fin m₃ → List ℕ
  /-- Factor of `Q₃`. -/
  L₃ : Matrix (Fin m₃) (Fin m₃) ℚ
  /-- Diagonal of `Q₃`. -/
  D₃ : Fin m₃ → ℚ

namespace SOSRegionCert

variable {n m₁ m₂ m₃ : ℕ}

/-- The multiplier `s = z₃ᵀ Q₃ z₃`. -/
def mult (c : SOSRegionCert n m₁ m₂ m₃) : MvPoly := gram c.z₃ (c.L₃ * diagonal c.D₃ * c.L₃ᵀ)

/-- The polynomial `V − ε |x|²`. -/
def lowerPoly (c : SOSRegionCert n m₁ m₂ m₃) : MvPoly := add c.V (smul (-c.eps) (sqNorm n))

/-- The polynomial `−∇V·f − 2αV − s·(c − V)`. -/
def regionPoly (f : Fin n → MvPoly) (c : SOSRegionCert n m₁ m₂ m₃) : MvPoly :=
  add (add (smul (-1) (lie c.V f)) (smul (-2 * c.alpha) c.V))
    (smul (-1) (mul c.mult (add (const c.level) (smul (-1) c.V))))

/-- Validity of a region-of-attraction certificate for `ẋ = f(x)`. -/
def Valid (f : Fin n → MvPoly) (c : SOSRegionCert n m₁ m₂ m₃) : Prop :=
  0 < c.eps ∧ 0 ≤ c.alpha ∧ (∀ i, 0 ≤ c.D₁ i) ∧ (∀ i, 0 ≤ c.D₂ i) ∧ (∀ i, 0 ≤ c.D₃ i) ∧
    eqv c.lowerPoly (gram c.z₁ (c.L₁ * diagonal c.D₁ * c.L₁ᵀ)) = true ∧
    eqv (c.regionPoly f) (gram c.z₂ (c.L₂ * diagonal c.D₂ * c.L₂ᵀ)) = true

instance (f : Fin n → MvPoly) (c : SOSRegionCert n m₁ m₂ m₃) : Decidable (c.Valid f) :=
  by unfold Valid; infer_instance

variable {f : Fin n → MvPoly} {c : SOSRegionCert n m₁ m₂ m₃}

/-- `ε |x|² ≤ V(x)`. -/
theorem Valid.lower (h : c.Valid f) (v : Fin n → ℝ) :
    c.eps * ∑ i, v i ^ 2 ≤ ev c.V (env v) := by
  have := SOSLyapunovCert.ev_gram_nonneg c.z₁ c.L₁ c.D₁ h.2.2.1 (env v)
  rw [← ev_eq_of_eqv h.2.2.2.2.2.1, lowerPoly, ev_add, ev_smul, ev_sqNorm] at this
  push_cast at this
  linarith

/-- **The Lyapunov inequality inside the region**: where `V(x) ≤ c`,
`(∇V · f)(x) ≤ −2α V(x)`. -/
theorem Valid.lie_le (h : c.Valid f) {x : ℕ → ℝ} (hx : ev c.V x ≤ c.level) :
    ev (lie c.V f) x ≤ -(2 * c.alpha) * ev c.V x := by
  have hg := SOSLyapunovCert.ev_gram_nonneg c.z₂ c.L₂ c.D₂ h.2.2.2.1 x
  have hs := SOSLyapunovCert.ev_gram_nonneg c.z₃ c.L₃ c.D₃ h.2.2.2.2.1 x
  rw [← ev_eq_of_eqv h.2.2.2.2.2.2, regionPoly, ev_add, ev_add, ev_smul, ev_smul, ev_smul,
    ev_mul, ev_add, ev_const, ev_smul] at hg
  rw [← mult] at hs
  have hm : 0 ≤ ev c.mult x * ((c.level : ℝ) + ((-1 : ℚ) : ℝ) * ev c.V x) :=
    mul_nonneg hs (by push_cast; linarith)
  push_cast at hg hm
  nlinarith

/-- **Decay inside the region of attraction**: a motion of `ẋ = f(x)` that starts with
`V(x(0)) < c` obeys `V(x(t)) ≤ e^{−2αt} V(x(0))` for `t ≥ 0`, so it never leaves the region.
The proof compares `V(x(t))` with `e^{−2αt}(V(x(0)) + δ) + δt` for every small `δ > 0`. -/
theorem Valid.decay (h : c.Valid f) {x : ℝ → Fin n → ℝ}
    (hx : ∀ t, HasDerivAt x (fun j => ev (f j) (env (x t))) t)
    (h0 : ev c.V (env (x 0)) < c.level) {T : ℝ} (hT : 0 ≤ T) :
    ev c.V (env (x T)) ≤ Real.exp (-(2 * c.alpha) * T) * ev c.V (env (x 0)) := by
  set a : ℝ := 2 * c.alpha
  have ha : 0 ≤ a := by simp only [a]; exact_mod_cast (by linarith [h.2.1] : (0 : ℚ) ≤ 2 * c.alpha)
  set V0 := ev c.V (env (x 0))
  set F := fun s => ev c.V (env (x s))
  have hF : ∀ s, HasDerivAt F (ev (lie c.V f) (env (x s))) s :=
    fun s => hasDerivAt_lie c.V f (hx s)
  have key : ∀ δ, 0 < δ → δ * (1 + T) ≤ c.level - V0 →
      F T ≤ Real.exp (-a * T) * (V0 + δ) + δ * T := by
    intro δ hδ hδc
    set B := fun s => Real.exp (-a * s) * (V0 + δ) + δ * s
    have hB : ∀ s, HasDerivAt B (Real.exp (-a * s) * (-a) * (V0 + δ) + δ) s := fun s => by
      have h1 : HasDerivAt (fun s => Real.exp (-a * s)) (Real.exp (-a * s) * (-a)) s := by
        simpa using ((hasDerivAt_id s).const_mul (-a)).exp
      have h2 : HasDerivAt (fun s => δ * s) δ s := by
        simpa using (hasDerivAt_id s).const_mul δ
      exact (h1.mul_const (V0 + δ)).add h2
    have := image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := T)
      (f := F) (f' := fun s => ev (lie c.V f) (env (x s)))
      (fun s _ => (hF s).continuousAt.continuousWithinAt)
      (fun s _ => (hF s).hasDerivWithinAt) (by simp [F, B, V0]; linarith) hB
      (fun s hs hFB => by
        have hs0 : 0 ≤ s := hs.1
        have he : Real.exp (-a * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        have hep := Real.exp_pos (-a * s)
        have hV0 : 0 ≤ V0 := le_trans (mul_nonneg (by exact_mod_cast h.1.le)
          (Finset.sum_nonneg fun i _ => sq_nonneg _)) (h.lower (x 0))
        have hin : F s ≤ c.level := by
          rw [hFB]
          have : Real.exp (-a * s) * (V0 + δ) ≤ V0 + δ := by nlinarith
          have : δ * s ≤ δ * T := mul_le_mul_of_nonneg_left hs.2.le hδ.le
          nlinarith
        have hd := h.lie_le (x := env (x s)) hin
        change ev (lie c.V f) (env (x s)) < _
        have : ev (lie c.V f) (env (x s)) ≤ -a * F s := by simpa [a, F] using hd
        rw [hFB] at this
        have : 0 ≤ a * δ * s := by positivity
        nlinarith) (Set.right_mem_Icc.2 hT)
    simpa [B] using this
  have hpos : 0 < c.level - V0 := by linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := min ((c.level - V0) / (1 + T)) (ε / (1 + T))
  have h1T : 0 < 1 + T := by linarith
  have hδ : 0 < δ := lt_min (div_pos hpos h1T) (div_pos hε h1T)
  have hδc : δ * (1 + T) ≤ c.level - V0 := by
    have := min_le_left ((c.level - V0) / (1 + T)) (ε / (1 + T))
    rwa [le_div_iff₀ h1T] at this
  have hδε : δ * (1 + T) ≤ ε := by
    have := min_le_right ((c.level - V0) / (1 + T)) (ε / (1 + T))
    rwa [le_div_iff₀ h1T] at this
  have hk := key δ hδ hδc
  have he : Real.exp (-a * T) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have : Real.exp (-a * T) * δ ≤ δ := by nlinarith [Real.exp_pos (-a * T)]
  calc F T ≤ Real.exp (-a * T) * (V0 + δ) + δ * T := hk
    _ ≤ Real.exp (-a * T) * V0 + ε := by nlinarith
    _ = Real.exp (-(2 * c.alpha) * T) * V0 + ε := by simp only [a]

/-- **Bound on every state inside the region**: under the same conditions,
`x(t)ᵢ² ≤ e^{−2αt} V(x(0)) / ε` for `t ≥ 0`. -/
theorem Valid.sq_le (h : c.Valid f) {x : ℝ → Fin n → ℝ}
    (hx : ∀ t, HasDerivAt x (fun j => ev (f j) (env (x t))) t)
    (h0 : ev c.V (env (x 0)) < c.level) {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    x t i ^ 2 ≤ Real.exp (-(2 * c.alpha) * t) * ev c.V (env (x 0)) / c.eps := by
  have he : (0 : ℝ) < c.eps := by exact_mod_cast h.1
  have hi : x t i ^ 2 ≤ ∑ j, x t j ^ 2 :=
    single_le_sum (f := fun j => x t j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
  rw [le_div_iff₀ he]
  calc x t i ^ 2 * c.eps ≤ c.eps * ∑ j, x t j ^ 2 := by nlinarith
    _ ≤ ev c.V (env (x t)) := h.lower _
    _ ≤ _ := h.decay hx h0 ht

/-- **Convergence** when `α > 0`: every motion that starts in the region goes to `0`. -/
theorem Valid.tendsto_zero (h : c.Valid f) (ha : 0 < c.alpha) {x : ℝ → Fin n → ℝ}
    (hx : ∀ t, HasDerivAt x (fun j => ev (f j) (env (x t))) t)
    (h0 : ev c.V (env (x 0)) < c.level) (i : Fin n) :
    Tendsto (fun t => x t i) atTop (𝓝 0) := by
  set C := ev c.V (env (x 0)) / c.eps
  have ha' : (0 : ℝ) < c.alpha := by exact_mod_cast ha
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(2 * (c.alpha : ℝ)) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  have hC : Tendsto (fun t : ℝ => Real.exp (-(2 * (c.alpha : ℝ)) * t) * C) atTop (𝓝 0) := by
    simpa using hexp.mul_const C
  have hsq : Tendsto (fun t => x t i ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC
      (Eventually.of_forall fun t => sq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := h.sq_le hx h0 ht i
    simp only [C]
    linarith [this, show Real.exp (-(2 * (c.alpha : ℝ)) * t) * ev c.V (env (x 0)) / c.eps =
      Real.exp (-(2 * (c.alpha : ℝ)) * t) * (ev c.V (env (x 0)) / c.eps) by ring]
  have habs : Tendsto (fun t => |x t i|) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq_eq_abs] using hsq.sqrt
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 habs

end SOSRegionCert

namespace SOSLyapunovCertQ

variable {n m₁ m₂ : ℕ}

/-- The certificate over `ℚ` with the same entries. -/
def toCert (c : SOSLyapunovCertQ n m₁ m₂) : SOSLyapunovCert n m₁ m₂ :=
  ⟨c.V, c.eps, c.alpha, c.z₁, c.L₁, c.D₁, c.z₂, c.L₂, c.D₂⟩

/-- The checker's `SOSLyapunovCertQ.Valid` (over `ℚ`, in `Defs`, written by hand) is
`SOSLyapunovCert.Valid`. -/
theorem valid_iff {f : Fin n → MvPoly} {c : SOSLyapunovCertQ n m₁ m₂} :
    c.Valid f ↔ c.toCert.Valid f := by
  simp only [Valid, SOSLyapunovCert.Valid, toCert, lowerPoly, decayPoly,
    SOSLyapunovCert.lowerPoly, SOSLyapunovCert.decayPoly, MatQ.ldl_eq, gramQ_eq]

end SOSLyapunovCertQ

namespace SOSRegionCertQ

variable {n m₁ m₂ m₃ : ℕ}

/-- The certificate over `ℚ` with the same entries. -/
def toCert (c : SOSRegionCertQ n m₁ m₂ m₃) : SOSRegionCert n m₁ m₂ m₃ :=
  ⟨c.V, c.eps, c.alpha, c.level, c.z₁, c.L₁, c.D₁, c.z₂, c.L₂, c.D₂, c.z₃, c.L₃, c.D₃⟩

/-- The checker's `SOSRegionCertQ.Valid` (over `ℚ`, in `Defs`, written by hand) is
`SOSRegionCert.Valid`. -/
theorem valid_iff {f : Fin n → MvPoly} {c : SOSRegionCertQ n m₁ m₂ m₃} :
    c.Valid f ↔ c.toCert.Valid f := by
  simp only [Valid, SOSRegionCert.Valid, toCert, regionPoly, mult, lowerPoly,
    SOSRegionCert.lowerPoly,
    SOSRegionCert.regionPoly, SOSRegionCert.mult, MatQ.ldl_eq, gramQ_eq]

end SOSRegionCertQ

end Englib
