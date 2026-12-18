/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Dynamics.Lyapunov.Switched.Defs
public import Englib.Core.Dynamics.Lyapunov.Discrete

/-!
# One Lyapunov certificate for several matrices: switched linear systems

Some systems change their matrix from one step to the next: `x[k+1] = A_{s(k)} x[k]`, where
`s(k)` picks one of finitely many **modes**. Examples: a control task whose command arrives one
or two samples late depending on the load (jitter), a plant that switches between operating
points, a network that sometimes drops a packet. The switching is arbitrary: nobody controls
it, and the guarantee must hold for every sequence.

A **common Lyapunov certificate** is one matrix `P` that works for every mode: `V(x) = xᵀ P x`,
with `P − ε I ≽ 0` and `ρ P − A_mᵀ P A_m ≽ 0` for every mode `m` (one `LDLᵀ` factorisation per
mode). Then `V` shrinks by at least `ρ` at every step, whatever the mode, so every trajectory
decays exponentially, for **every** switching sequence.

## Main definitions

* `StateSpace.SwitchedLyapunovCert`, `StateSpace.SwitchedLyapunovCert.Valid` (decidable over
  `ℚ`).

## Main statements

* `SwitchedLyapunovCertQ.valid_iff`: the checker's certificate (over `Rat`, without
  Mathlib) is valid exactly when the model's is.
* `SwitchedLyapunovCert.Valid.decay`: `V(x[k]) ≤ ρᵏ V(x[0])` for every switching sequence.
* `SwitchedLyapunovCert.Valid.sq_le`, `SwitchedLyapunovCert.Valid.sq_le_inv`: every state
  obeys `x[k]ᵢ² ≤ ρᵏ V(x[0]) / ε`, and the tighter `x[k]ᵢ² ≤ (P⁻¹)ᵢᵢ ρᵏ V(x[0])`.
* `SwitchedLyapunovCert.Valid.tendsto_zero`: every state tends to `0`.

## Implementation notes

Each mode's part of the certificate is an ordinary `LyapunovCert` (`toCert`), so the results of
`Englib.Core.Dynamics.Lyapunov.Discrete` apply one step at a time. A common quadratic `V` is a
sufficient condition, not a necessary one: a switched system can be stable for every sequence
without one. Each mode being stable on its own is not enough: switching between two stable
matrices can make the state grow.

## References

* [D. Liberzon, *Switching in Systems and Control*][liberzon2003switching]

## Tags

switched system, common Lyapunov function, arbitrary switching, jitter, certificate

## Summary

- Contents: switched systems `x[k+1] = A_{s(k)} x[k]`: one Lyapunov certificate common to every mode
- Results: **exponential decay for every switching sequence**, per-state bounds, **convergence to
  0**
-/

@[expose] public section

open Matrix Filter Topology

namespace Englib

namespace StateSpace

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {σ μ : Type} [Fintype σ] [DecidableEq σ]

/-- A common Lyapunov certificate for the modes `A m` (see the module docstring). -/
structure SwitchedLyapunovCert (μ σ K : Type) where
  /-- The Lyapunov matrix, shared by every mode; `V(x) = xᵀ P x`. -/
  P : Matrix σ σ K
  /-- Lower bound: `V(x) ≥ ε ‖x‖²`. -/
  eps : K
  /-- Contraction rate for every mode: `V(A_m x) ≤ ρ V(x)`. -/
  rho : K
  /-- Factor of `P − ε I`. -/
  L₁ : Matrix σ σ K
  /-- Diagonal for `P − ε I`. -/
  D₁ : σ → K
  /-- For each mode `m`, a factor of `ρ P − A_mᵀ P A_m`. -/
  L₂ : μ → Matrix σ σ K
  /-- For each mode `m`, the diagonal for `ρ P − A_mᵀ P A_m`. -/
  D₂ : μ → σ → K

namespace SwitchedLyapunovCert

/-- Validity of a common Lyapunov certificate for the modes `A`. -/
def Valid (A : μ → Matrix σ σ K) (c : SwitchedLyapunovCert μ σ K) : Prop :=
  0 < c.eps ∧ 0 ≤ c.rho ∧ c.rho < 1 ∧ PSDCert (c.P - c.eps • 1) c.L₁ c.D₁ ∧
    ∀ m, PSDCert (c.rho • c.P - (A m)ᵀ * c.P * A m) (c.L₂ m) (c.D₂ m)

instance [Fintype μ] (A : μ → Matrix σ σ K) (c : SwitchedLyapunovCert μ σ K) :
    Decidable (c.Valid A) :=
  by unfold Valid; infer_instance

/-- The part of the certificate for the mode `m`: an ordinary Lyapunov certificate. -/
def toCert (c : SwitchedLyapunovCert μ σ K) (m : μ) : LyapunovCert σ K :=
  ⟨c.P, c.eps, c.rho, c.L₁, c.D₁, c.L₂ m, c.D₂ m⟩

variable {A : μ → Matrix σ σ K} {c : SwitchedLyapunovCert μ σ K}

omit [IsStrictOrderedRing K] in
/-- Each mode's part is a valid Lyapunov certificate for that mode. -/
theorem Valid.toCert (h : c.Valid A) (m : μ) : (c.toCert m).Valid (A m) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2 m⟩

/-- `ε ‖x‖² ≤ V(x)`. -/
theorem Valid.lower (h : c.Valid A) (x : σ → K) : c.eps * (x ⬝ᵥ x) ≤ quadForm c.P x := by
  have := h.2.2.2.1.nonneg x
  rw [quadForm_sub, quadForm_smul, quadForm_one] at this
  linarith

/-- `V ≥ 0`. -/
theorem Valid.quadForm_nonneg (h : c.Valid A) (x : σ → K) : 0 ≤ quadForm c.P x := by
  have hx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  exact le_trans (mul_nonneg h.1.le hx) (h.lower x)

omit [IsStrictOrderedRing K] in
/-- The common Lyapunov matrix is symmetric. -/
theorem Valid.symm (h : c.Valid A) : c.Pᵀ = c.P := by
  have e := PSDCert.transpose_eq h.2.2.2.1
  rw [transpose_sub, transpose_smul, transpose_one] at e
  exact sub_left_inj.mp e

/-- **Exponential decay for every switching sequence**: if `x[k+1] = A_{s(k)} x[k]`, then
`V(x[k]) ≤ ρᵏ V(x[0])`. -/
theorem Valid.decay (h : c.Valid A) {s : ℕ → μ} {x : ℕ → σ → K}
    (hx : ∀ k, x (k + 1) = A (s k) *ᵥ x k) (k : ℕ) :
    quadForm c.P (x k) ≤ c.rho ^ k * quadForm c.P (x 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hx k, pow_succ', mul_assoc]
    exact ((h.toCert (s k)).step (x k)).trans (mul_le_mul_of_nonneg_left ih h.2.1)

/-- **Transient bound for every switching sequence**: `x[k]ᵢ² ≤ ρᵏ V(x[0]) / ε`. -/
theorem Valid.sq_le (h : c.Valid A) {s : ℕ → μ} {x : ℕ → σ → K}
    (hx : ∀ k, x (k + 1) = A (s k) *ᵥ x k) (k : ℕ) (i : σ) :
    x k i ^ 2 ≤ c.rho ^ k * quadForm c.P (x 0) / c.eps := by
  have hi : x k i ^ 2 ≤ x k ⬝ᵥ x k := by
    rw [sq]
    exact Finset.single_le_sum (f := fun j => x k j * x k j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  rw [le_div_iff₀ h.1]
  calc x k i ^ 2 * c.eps ≤ (x k ⬝ᵥ x k) * c.eps := mul_le_mul_of_nonneg_right hi h.1.le
    _ = c.eps * (x k ⬝ᵥ x k) := mul_comm _ _
    _ ≤ quadForm c.P (x k) := h.lower _
    _ ≤ _ := h.decay hx k

/-- **Per-state bound for every switching sequence**: with `P G = 1` (`G = P⁻¹`),
`x[k]ᵢ² ≤ Gᵢᵢ ρᵏ V(x[0])`, never more than the bound of `Valid.sq_le`. -/
theorem Valid.sq_le_inv (h : c.Valid A) {G : Matrix σ σ K} (hG : c.P * G = 1) {s : ℕ → μ}
    {x : ℕ → σ → K} (hx : ∀ k, x (k + 1) = A (s k) *ᵥ x k) (k : ℕ) (i : σ) :
    x k i ^ 2 ≤ G i i * (c.rho ^ k * quadForm c.P (x 0)) :=
  (sq_le_inv_mul_quadForm h.symm h.quadForm_nonneg hG _ i).trans
    (mul_le_mul_of_nonneg_left (h.decay hx k) (inv_diag_nonneg h.quadForm_nonneg hG i))

/-- **Asymptotic stability under arbitrary switching**: every state tends to `0`, for every
switching sequence. -/
theorem Valid.tendsto_zero [Archimedean K] [TopologicalSpace K] [OrderTopology K]
    (h : c.Valid A) {s : ℕ → μ} {x : ℕ → σ → K} (hx : ∀ k, x (k + 1) = A (s k) *ᵥ x k)
    (i : σ) : Tendsto (fun k => x k i) atTop (𝓝 0) := by
  set C := quadForm c.P (x 0) / c.eps
  have hC : Tendsto (fun k : ℕ => C * c.rho ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h.2.1 h.2.2.1).const_mul C
  have hsq : Tendsto (fun k => x k i ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC
      (fun k => sq_nonneg _) fun k => ?_
    have := h.sq_le hx k i
    simp only [C]
    calc _ ≤ c.rho ^ k * quadForm c.P (x 0) / c.eps := this
      _ = quadForm c.P (x 0) / c.eps * c.rho ^ k := by ring
  rw [tendsto_order]
  constructor
  · intro a ha
    have hb : (0 : K) < (-a) ^ 2 := pow_pos (by linarith) 2
    filter_upwards [(tendsto_order.1 hsq).2 _ hb] with k hk
    have := (abs_lt_of_sq_lt_sq' hk (by linarith)).1
    linarith
  · intro b hb
    have hb2 : (0 : K) < b ^ 2 := by positivity
    filter_upwards [(tendsto_order.1 hsq).2 _ hb2] with k hk
    exact (abs_lt_of_sq_lt_sq' hk hb.le).2

end SwitchedLyapunovCert

end StateSpace

/-! ### The checker's definitions are the model's -/

namespace SwitchedLyapunovCertQ

variable {m : ℕ} {ι : Type} [MatQ.Enum ι] [MatQ.LawfulEnum ι] [Fintype ι] [DecidableEq ι]

/-- The certificate over `ℚ` with the same entries. -/
def toCert (c : SwitchedLyapunovCertQ m ι) : StateSpace.SwitchedLyapunovCert (Fin m) ι ℚ :=
  ⟨c.P, c.eps, c.rho, c.L₁, c.D₁, c.L₂, c.D₂⟩

/-- **The checker's validity is the model's.** -/
theorem valid_iff {A : Fin m → ι → ι → ℚ} {c : SwitchedLyapunovCertQ m ι} :
    c.Valid A ↔ c.toCert.Valid fun k => MatQ.asMat (A k) := by
  simp only [Valid, StateSpace.SwitchedLyapunovCert.Valid, toCert,
    LyapunovCertQ.decayMatrix_eq, MatQ.sub_eq, MatQ.smul_eq, MatQ.one_eq, MatQ.psdCert_iff]

end SwitchedLyapunovCertQ

end Englib
