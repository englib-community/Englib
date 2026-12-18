/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Dynamics.Lyapunov.SOSDiscrete.Defs
public import Englib.Core.Dynamics.Lyapunov.SOS

/-!
# Polynomial Lyapunov functions in discrete time

For a **polynomial map** `x[k+1] = f(x[k])` (each `fⱼ` a polynomial with fraction
coefficients), a **discrete SOS certificate** gives a polynomial `V`, constants `ε > 0` and
`0 ≤ ρ ≤ 1`, a level `c` and a multiplier `s(x) = z₃ᵀ Q₃ z₃ ≥ 0`, with
`V − ε|x|² = z₁ᵀ Q₁ z₁` and `ρ V − V∘f − s·(c − V) = z₂ᵀ Q₂ z₂`. Then `V(f(x)) ≤ ρ V(x)`
wherever `V(x) ≤ c`, so every motion that starts with `V(x[0]) ≤ c` stays there and obeys
`V(x[k]) ≤ ρᵏ V(x[0])`. With no multiplier (`m₃ = 0`) the level plays no part and the claim
holds from every start.

## Main definitions

* `MvPoly.fext f`: the vector field as a family indexed by `ℕ` (zero beyond `n`).
* `DTSOSCert`, `DTSOSCert.Valid` (decidable).

## Main statements

* `DTSOSCert.Valid.step_le`: `V(f(x)) ≤ ρ V(x)` when `V(x) ≤ c` or there is no multiplier.
* `DTSOSCert.Valid.decay`, `Valid.sq_le` (`x[k]ᵢ² ≤ ρᵏ V(x[0]) / ε`), `Valid.tendsto_zero`
  (when `ρ < 1`).

## Implementation notes

`V(f(x))` is computed exactly by substitution (`MvPoly.comp`), so its degree is the product
of the degrees: keep both small.

## Tags

sum of squares, polynomial map, discrete time, region of attraction, Lyapunov function

## Summary

- Contents: polynomial Lyapunov functions for `x[k+1] = f(x[k])` with `f` polynomial (`V`, `ε`, `ρ`,
  a level and a multiplier, three Gram forms; `V∘f` computed exactly by substitution)
- Results: `V(f(x)) ≤ ρ V(x)` in the region, **every motion that starts in it stays there**, `x[k]ᵢ²
  ≤ ρᵏ V(x[0])/ε`, **convergence to 0** when `ρ < 1`; global without multiplier
-/

@[expose] public section

open Finset Filter Topology Matrix

namespace Englib

namespace MvPoly

/-- One step of the map at the point `v`. -/
noncomputable def stepMap {n : ℕ} (f : Fin n → MvPoly) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun j => ev (f j) (env v)

lemma env_stepMap {n : ℕ} (f : Fin n → MvPoly) (v : Fin n → ℝ) :
    env (stepMap f v) = fun i => ev (fext f i) (env v) := by
  funext i
  by_cases h : i < n <;> simp [env, stepMap, fext, h]

end MvPoly

open MvPoly

/-- A discrete-time SOS certificate (see the module docstring). -/
structure DTSOSCert (n m₁ m₂ m₃ : ℕ) where
  /-- The Lyapunov function, a polynomial. -/
  V : MvPoly
  /-- Lower bound: `V(x) ≥ ε |x|²`. -/
  eps : ℚ
  /-- Decay factor per step: `V(f(x)) ≤ ρ V(x)`. -/
  rho : ℚ
  /-- The level `c` of the region `V(x) ≤ c` (unused without multiplier). -/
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
  /-- Monomials of the multiplier (none for a global certificate). -/
  z₃ : Fin m₃ → List ℕ
  /-- Factor of `Q₃`. -/
  L₃ : Matrix (Fin m₃) (Fin m₃) ℚ
  /-- Diagonal of `Q₃`. -/
  D₃ : Fin m₃ → ℚ

namespace DTSOSCert

variable {n m₁ m₂ m₃ : ℕ}

/-- The multiplier `s = z₃ᵀ Q₃ z₃`. -/
def mult (c : DTSOSCert n m₁ m₂ m₃) : MvPoly := gram c.z₃ (c.L₃ * diagonal c.D₃ * c.L₃ᵀ)

/-- The polynomial `V − ε |x|²`. -/
def lowerPoly (c : DTSOSCert n m₁ m₂ m₃) : MvPoly := add c.V (smul (-c.eps) (sqNorm n))

/-- The polynomial `ρ V − V∘f − s·(c − V)`. -/
def stepPoly (f : Fin n → MvPoly) (c : DTSOSCert n m₁ m₂ m₃) : MvPoly :=
  add (add (smul c.rho c.V) (smul (-1) (comp c.V (fext f))))
    (smul (-1) (mul c.mult (add (const c.level) (smul (-1) c.V))))

/-- Validity of a discrete SOS certificate for `x[k+1] = f(x[k])`. -/
def Valid (f : Fin n → MvPoly) (c : DTSOSCert n m₁ m₂ m₃) : Prop :=
  0 < c.eps ∧ 0 ≤ c.rho ∧ c.rho ≤ 1 ∧ (∀ i, 0 ≤ c.D₁ i) ∧ (∀ i, 0 ≤ c.D₂ i) ∧
    (∀ i, 0 ≤ c.D₃ i) ∧ eqv c.lowerPoly (gram c.z₁ (c.L₁ * diagonal c.D₁ * c.L₁ᵀ)) = true ∧
    eqv (c.stepPoly f) (gram c.z₂ (c.L₂ * diagonal c.D₂ * c.L₂ᵀ)) = true

instance (f : Fin n → MvPoly) (c : DTSOSCert n m₁ m₂ m₃) : Decidable (c.Valid f) :=
  by unfold Valid; infer_instance

variable {f : Fin n → MvPoly} {c : DTSOSCert n m₁ m₂ m₃}

/-- `ε |x|² ≤ V(x)`. -/
theorem Valid.lower (h : c.Valid f) (v : Fin n → ℝ) :
    c.eps * ∑ i, v i ^ 2 ≤ ev c.V (env v) := by
  have := SOSLyapunovCert.ev_gram_nonneg c.z₁ c.L₁ c.D₁ h.2.2.2.1 (env v)
  rw [← ev_eq_of_eqv h.2.2.2.2.2.2.1, lowerPoly, ev_add, ev_smul, ev_sqNorm] at this
  push_cast at this
  linarith

/-- `0 ≤ V(x)`. -/
theorem Valid.nonneg (h : c.Valid f) (v : Fin n → ℝ) : 0 ≤ ev c.V (env v) :=
  le_trans (mul_nonneg (by exact_mod_cast h.1.le) (sum_nonneg fun i _ => sq_nonneg _))
    (h.lower v)

/-- Without multiplier, `s = 0`. -/
lemma ev_mult_of_zero (hm : m₃ = 0) (x : ℕ → ℝ) : ev c.mult x = 0 := by
  subst hm
  simp [mult, gram]

/-- **One step**: `V(f(x)) ≤ ρ V(x)` when `V(x) ≤ c`, or everywhere without multiplier. -/
theorem Valid.step_le (h : c.Valid f) (v : Fin n → ℝ)
    (hv : ev c.V (env v) ≤ c.level ∨ m₃ = 0) :
    ev c.V (env (stepMap f v)) ≤ c.rho * ev c.V (env v) := by
  have hg := SOSLyapunovCert.ev_gram_nonneg c.z₂ c.L₂ c.D₂ h.2.2.2.2.1 (env v)
  have hs := SOSLyapunovCert.ev_gram_nonneg c.z₃ c.L₃ c.D₃ h.2.2.2.2.2.1 (env v)
  rw [← ev_eq_of_eqv h.2.2.2.2.2.2.2, stepPoly, ev_add, ev_add, ev_smul, ev_smul, ev_comp,
    ev_smul, ev_mul, ev_add, ev_const, ev_smul] at hg
  rw [env_stepMap]
  have hm : 0 ≤ ev c.mult (env v) * ((c.level : ℝ) + ((-1 : ℚ) : ℝ) * ev c.V (env v)) := by
    rcases hv with hv | hv
    · exact mul_nonneg hs (by push_cast; linarith)
    · rw [ev_mult_of_zero hv]; simp
  push_cast at hg hm
  linarith

/-- **Decay along every motion** that starts with `V(x[0]) ≤ c` (any start without
multiplier): `V(x[k]) ≤ ρᵏ V(x[0])`, so the motion never leaves the region. -/
theorem Valid.decay (h : c.Valid f) {x : ℕ → Fin n → ℝ} (hx : ∀ k, x (k + 1) = stepMap f (x k))
    (h0 : ev c.V (env (x 0)) ≤ c.level ∨ m₃ = 0) (k : ℕ) :
    ev c.V (env (x k)) ≤ (c.rho : ℝ) ^ k * ev c.V (env (x 0)) := by
  have hr0 : (0 : ℝ) ≤ c.rho := by exact_mod_cast h.2.1
  have hr1 : (c.rho : ℝ) ≤ 1 := by exact_mod_cast h.2.2.1
  induction k with
  | zero => simp
  | succ k ih =>
    have hin : ev c.V (env (x k)) ≤ c.level ∨ m₃ = 0 := by
      rcases h0 with h0 | h0
      · left
        have hp : (c.rho : ℝ) ^ k ≤ 1 := pow_le_one₀ hr0 hr1
        nlinarith [h.nonneg (x 0)]
      · exact Or.inr h0
    rw [hx k, pow_succ', mul_assoc]
    exact (h.step_le (x k) hin).trans (mul_le_mul_of_nonneg_left ih hr0)

/-- **Bound on every state**: under the same conditions, `x[k]ᵢ² ≤ ρᵏ V(x[0]) / ε`. -/
theorem Valid.sq_le (h : c.Valid f) {x : ℕ → Fin n → ℝ} (hx : ∀ k, x (k + 1) = stepMap f (x k))
    (h0 : ev c.V (env (x 0)) ≤ c.level ∨ m₃ = 0) (k : ℕ) (i : Fin n) :
    x k i ^ 2 ≤ (c.rho : ℝ) ^ k * ev c.V (env (x 0)) / c.eps := by
  have he : (0 : ℝ) < c.eps := by exact_mod_cast h.1
  have hi : x k i ^ 2 ≤ ∑ j, x k j ^ 2 :=
    single_le_sum (f := fun j => x k j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
  rw [le_div_iff₀ he]
  calc x k i ^ 2 * c.eps ≤ c.eps * ∑ j, x k j ^ 2 := by nlinarith
    _ ≤ ev c.V (env (x k)) := h.lower _
    _ ≤ _ := h.decay hx h0 k

/-- **Convergence** when `ρ < 1`: every such motion goes to `0`. -/
theorem Valid.tendsto_zero (h : c.Valid f) (hr : c.rho < 1) {x : ℕ → Fin n → ℝ}
    (hx : ∀ k, x (k + 1) = stepMap f (x k)) (h0 : ev c.V (env (x 0)) ≤ c.level ∨ m₃ = 0)
    (i : Fin n) : Tendsto (fun k => x k i) atTop (𝓝 0) := by
  set C := ev c.V (env (x 0)) / c.eps
  have hr0 : (0 : ℝ) ≤ c.rho := by exact_mod_cast h.2.1
  have hr1 : (c.rho : ℝ) < 1 := by exact_mod_cast hr
  have hC : Tendsto (fun k : ℕ => C * (c.rho : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul C
  have hsq : Tendsto (fun k => x k i ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC
      (fun k => sq_nonneg _) fun k => ?_
    have := h.sq_le hx h0 k i
    simp only [C]
    calc _ ≤ (c.rho : ℝ) ^ k * ev c.V (env (x 0)) / c.eps := this
      _ = ev c.V (env (x 0)) / c.eps * (c.rho : ℝ) ^ k := by ring
  have habs : Tendsto (fun k => |x k i|) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq_eq_abs] using hsq.sqrt
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 habs

end DTSOSCert

namespace DTSOSCertQ

variable {n m₁ m₂ m₃ : ℕ}

/-- The certificate over `ℚ` with the same entries. -/
def toCert (c : DTSOSCertQ n m₁ m₂ m₃) : DTSOSCert n m₁ m₂ m₃ :=
  ⟨c.V, c.eps, c.rho, c.level, c.z₁, c.L₁, c.D₁, c.z₂, c.L₂, c.D₂, c.z₃, c.L₃, c.D₃⟩

/-- The checker's `DTSOSCertQ.Valid` (over `ℚ`, in `Defs`, written by hand) is
`DTSOSCert.Valid`. -/
theorem valid_iff {f : Fin n → MvPoly} {c : DTSOSCertQ n m₁ m₂ m₃} :
    c.Valid f ↔ c.toCert.Valid f := by
  simp only [Valid, DTSOSCert.Valid, toCert, stepPoly, mult, lowerPoly, DTSOSCert.lowerPoly,
    DTSOSCert.stepPoly, DTSOSCert.mult, MatQ.ldl_eq, gramQ_eq]

end DTSOSCertQ

end Englib
