/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Data.Matrix.Block
public import Englib.Core.Dynamics.Lyapunov.Discrete
public import Englib.Core.QuadForm
public import Englib.Core.MatQ
public import Englib.Control.Sector.Defs

/-!
# Sector nonlinearities: stability for every nonlinearity in a sector (circle criterion)

Many devices are linear except for one part: an actuator that saturates, a valve with a dead
zone, a friction law, a quantiser. A **Lur'e system** separates the two:
`x[k+1] = A x[k] + B φ[k]`, where `y = C x` is the input of the nonlinear part and `φ` its
output. Little is known about each nonlinearity, only a **sector**: for each channel `i`,
`φᵢ` lies between `aᵢ yᵢ` and `bᵢ yᵢ`, that is `(φᵢ − aᵢ yᵢ)(φᵢ − bᵢ yᵢ) ≤ 0`. A saturation
`sat(y)` lies in the sector `[0, 1]`, a dead zone too.

A **sector certificate** gives `P`, `ε > 0`, a rate `0 ≤ ρ < 1` and multipliers `τᵢ ≥ 0`
with `P − ε I ≽ 0` and
`M = [[ρP − AᵀPA + Cᵀ T_ab C, −AᵀPB − Cᵀ T_s / 2], [·, T − BᵀPB]] ≽ 0`,
where `T = diag(τ)`, `T_ab = diag(τᵢ aᵢ bᵢ)` and `T_s = diag(τᵢ (aᵢ + bᵢ))`. Then
`V(x) = xᵀ P x` decreases by the factor `ρ` at every step, **for every nonlinearity in the
sector**, even one that changes with time: this is the S-procedure behind the discrete-time
circle criterion.

## Main definitions

* `Lure`: the linear part `(A, B, C)`.
* `InSector a b y φ`: `(φ − a y)(φ − b y) ≤ 0`.
* `Lure.sectorMatrix`: the matrix `M` above.
* `Lure.SectorCert`, `Lure.SectorCert.Valid` (decidable over `ℚ`).

## Main statements

* `Lure.quadForm_sectorMatrix`: `(x, φ)ᵀ M (x, φ) = ρ V(x) − V(x⁺) + Σᵢ τᵢ (φᵢ − aᵢyᵢ)(φᵢ − bᵢyᵢ)`.
* `Lure.SectorCert.Valid.step_le`: `V(A x + B φ) ≤ ρ V(x)` when every `φᵢ` is in its sector.
* `Lure.SectorCert.Valid.decay`: `V(x[k]) ≤ ρᵏ V(x[0])` along every motion whose
  nonlinearities stay in their sectors.
* `Lure.SectorCert.Valid.sq_le`: `x[k]ᵢ² ≤ ρᵏ V(x[0]) / ε`; `Valid.sq_le_inv`:
  `x[k]ᵢ² ≤ (P⁻¹)ᵢᵢ ρᵏ V(x[0])`.
* `Lure.SectorCert.Valid.tendsto_zero`: every motion goes to `0`.
* `SectorCertQ.valid_iff`: the checker's validity (`Englib.Control.Sector.Defs`, over `Rat`
  without Mathlib) is `Lure.SectorCert.Valid`.

## Implementation notes

Nothing is assumed about the nonlinearity except the sector at each step: it may depend on
time, on the past, or be chosen by an adversary. The claim fails outside the sector (a
saturation of `y` stays in `[0, 1]` for every `y`, but a sector that holds only for small
`y` gives nothing here). The condition is sufficient, not necessary: no certificate does not
mean instability.

## References

* [S. Boyd et al., *Linear matrix inequalities in system and control
  theory*][boyd1994lmi]

## Tags

Lur'e system, absolute stability, circle criterion, sector nonlinearity, saturation,
dead zone, S-procedure, Lyapunov

## Summary

- Contents: a loop with a nonlinear part known only by a sector (saturation, dead zone, uncertain
  gain): `x⁺ = A x + B φ`, `y = C x`
- Results: `V(x⁺) ≤ ρV(x)` **for every nonlinearity in the sector**, decay, per-state bounds,
  convergence (circle criterion)

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

open Matrix Finset

namespace Englib

/-- A Lur'e system `x[k+1] = A x[k] + B φ[k]`, `y = C x`: the linear part of a loop closed
through a nonlinearity `φ` of `y` (one channel per element of `ι`). -/
structure Lure (K σ ι : Type) where
  /-- State matrix. -/
  A : Matrix σ σ K
  /-- Input matrix of the nonlinearity's output `φ`. -/
  B : Matrix σ ι K
  /-- Output matrix: the nonlinearity's input is `y = C x`. -/
  C : Matrix ι σ K

/-- `φ` lies in the sector `[a, b]` at `y`: `(φ − a y)(φ − b y) ≤ 0`, so between `a y` and
`b y` (when `a ≤ b`). -/
def InSector {K : Type} [Field K] [LinearOrder K] (a b y φ : K) : Prop :=
  (φ - a * y) * (φ - b * y) ≤ 0

namespace Lure

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {σ ι : Type} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]

/-- One step `A x + B φ`. -/
def step (G : Lure K σ ι) (x : σ → K) (φ : ι → K) : σ → K := G.A *ᵥ x + G.B *ᵥ φ

/-- The sector matrix of `G` for `P`, `ρ`, the multipliers `τ` and the sectors `[a, b]` (see
the module docstring). -/
def sectorMatrix (G : Lure K σ ι) (P : Matrix σ σ K) (rho : K) (tau a b : ι → K) :
    Matrix (σ ⊕ ι) (σ ⊕ ι) K :=
  fromBlocks (rho • P - G.Aᵀ * P * G.A + G.Cᵀ * diagonal (fun i => tau i * a i * b i) * G.C)
    (-(G.Aᵀ * P * G.B) - (1 / 2 : K) • (G.Cᵀ * diagonal (fun i => tau i * (a i + b i))))
    (-(G.Bᵀ * P * G.A) - (1 / 2 : K) • (diagonal (fun i => tau i * (a i + b i)) * G.C))
    (diagonal tau - G.Bᵀ * P * G.B)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `v ⬝ (diag d · w) = Σᵢ dᵢ vᵢ wᵢ`. -/
private lemma dot_diag (d v w : ι → K) :
    v ⬝ᵥ (diagonal d *ᵥ w) = ∑ i, d i * v i * w i := by
  simp only [dotProduct, mulVec_diagonal]
  exact sum_congr rfl fun i _ => by ring

omit [DecidableEq σ] in
/-- The quadratic form of the sector matrix is the one-step balance plus the sector terms:
`(x, φ)ᵀ M (x, φ) = ρ V(x) − V(A x + B φ) + Σᵢ τᵢ (φᵢ − aᵢ yᵢ)(φᵢ − bᵢ yᵢ)`, `y = C x`. -/
theorem quadForm_sectorMatrix (G : Lure K σ ι) (P : Matrix σ σ K) (rho : K) (tau a b : ι → K)
    (x : σ → K) (φ : ι → K) :
    quadForm (sectorMatrix G P rho tau a b) (Sum.elim x φ) =
      rho * quadForm P x - quadForm P (G.step x φ) +
        ∑ i, tau i * ((φ i - a i * (G.C *ᵥ x) i) * (φ i - b i * (G.C *ᵥ x) i)) := by
  simp only [quadForm, sectorMatrix, step, fromBlocks_mulVec, sumElim_dotProduct_sumElim,
    sub_mulVec, add_mulVec, neg_mulVec, smul_mulVec, ← mulVec_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_neg, dotProduct_smul, add_dotProduct,
    mulVec_add, smul_eq_mul, Sum.elim_comp_inl, Sum.elim_comp_inr]
  simp only [dotProduct_mulVec _ (_ᵀ), vecMul_transpose, dot_diag]
  have e1 : ∑ i, tau i * ((φ i - a i * (G.C *ᵥ x) i) * (φ i - b i * (G.C *ᵥ x) i)) =
      ∑ i, tau i * a i * b i * (G.C *ᵥ x) i * (G.C *ᵥ x) i -
        ∑ i, tau i * (a i + b i) * (G.C *ᵥ x) i * φ i + ∑ i, tau i * φ i * φ i := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, tau i * (a i + b i) * φ i * (G.C *ᵥ x) i =
      ∑ i, tau i * (a i + b i) * (G.C *ᵥ x) i * φ i := sum_congr rfl fun i _ => by ring
  rw [e1, e2, dotProduct_comm (G.B *ᵥ φ) (P *ᵥ G.A *ᵥ x)]
  ring

/-- A sector certificate: `P`, `ε`, `ρ`, the multipliers `τ`, and `LDLᵀ` factorisations of
`P − ε I` and of the sector matrix. -/
structure SectorCert (σ ι K : Type) where
  /-- The Lyapunov matrix. -/
  P : Matrix σ σ K
  /-- Lower bound: `P ≽ ε I`. -/
  eps : K
  /-- The decay factor of `V` per step. -/
  rho : K
  /-- The multipliers `τᵢ ≥ 0`, one per channel. -/
  tau : ι → K
  /-- Lower slopes `aᵢ` of the sectors. -/
  a : ι → K
  /-- Upper slopes `bᵢ` of the sectors. -/
  b : ι → K
  /-- Factor of `P − ε I`. -/
  L₁ : Matrix σ σ K
  /-- Diagonal for `P − ε I`. -/
  D₁ : σ → K
  /-- Factor of the sector matrix. -/
  L₂ : Matrix (σ ⊕ ι) (σ ⊕ ι) K
  /-- Diagonal for the sector matrix. -/
  D₂ : σ ⊕ ι → K

namespace SectorCert

/-- Validity of a sector certificate for `G`. -/
def Valid (G : Lure K σ ι) (c : SectorCert σ ι K) : Prop :=
  0 < c.eps ∧ 0 ≤ c.rho ∧ c.rho < 1 ∧ (∀ i, 0 ≤ c.tau i) ∧
    PSDCert (c.P - c.eps • 1) c.L₁ c.D₁ ∧
    PSDCert (sectorMatrix G c.P c.rho c.tau c.a c.b) c.L₂ c.D₂

instance (G : Lure K σ ι) (c : SectorCert σ ι K) : Decidable (c.Valid G) :=
  by unfold Valid; infer_instance

variable {G : Lure K σ ι} {c : SectorCert σ ι K}

/-- `ε |x|² ≤ V(x)`. -/
theorem Valid.lower (h : c.Valid G) (x : σ → K) : c.eps * (x ⬝ᵥ x) ≤ quadForm c.P x := by
  have := h.2.2.2.2.1.nonneg x
  simp only [quadForm, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at this
  unfold quadForm
  linarith

/-- `0 ≤ V(x)`. -/
theorem Valid.quadForm_nonneg (h : c.Valid G) (x : σ → K) : 0 ≤ quadForm c.P x :=
  le_trans (mul_nonneg h.1.le (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)))
    (h.lower x)

omit [IsStrictOrderedRing K] in
/-- `P` is symmetric (from the factorisation of `P − ε I`). -/
theorem Valid.symm (h : c.Valid G) : c.Pᵀ = c.P := by
  have e := PSDCert.transpose_eq h.2.2.2.2.1
  rw [transpose_sub, transpose_smul, transpose_one] at e
  exact sub_left_inj.mp e

/-- **One step, for every nonlinearity in the sector**: if each `φᵢ` is in `[aᵢ, bᵢ]` at
`yᵢ = (C x)ᵢ`, then `V(A x + B φ) ≤ ρ V(x)`. -/
theorem Valid.step_le (h : c.Valid G) (x : σ → K) {φ : ι → K}
    (hφ : ∀ i, InSector (c.a i) (c.b i) ((G.C *ᵥ x) i) (φ i)) :
    quadForm c.P (G.step x φ) ≤ c.rho * quadForm c.P x := by
  have hM := h.2.2.2.2.2.nonneg (Sum.elim x φ)
  rw [quadForm_sectorMatrix] at hM
  have hs : ∑ i, c.tau i * ((φ i - c.a i * (G.C *ᵥ x) i) * (φ i - c.b i * (G.C *ᵥ x) i)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (h.2.2.2.1 i) (hφ i)
  linarith

/-- **Exponential decay for every nonlinearity in the sector**: if
`x[k+1] = A x[k] + B φ[k]` with every `φ[k]ᵢ` in its sector at `(C x[k])ᵢ` (the
nonlinearity may change with time), then `V(x[k]) ≤ ρᵏ V(x[0])`. -/
theorem Valid.decay (h : c.Valid G) {x : ℕ → σ → K} {φ : ℕ → ι → K}
    (hx : ∀ k, x (k + 1) = G.step (x k) (φ k))
    (hφ : ∀ k i, InSector (c.a i) (c.b i) ((G.C *ᵥ x k) i) (φ k i)) (k : ℕ) :
    quadForm c.P (x k) ≤ c.rho ^ k * quadForm c.P (x 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hx k, pow_succ', mul_assoc]
    exact (h.step_le (x k) (hφ k)).trans (mul_le_mul_of_nonneg_left ih h.2.1)

/-- **Transient bound**: under the same conditions, `x[k]ᵢ² ≤ ρᵏ V(x[0]) / ε`. -/
theorem Valid.sq_le (h : c.Valid G) {x : ℕ → σ → K} {φ : ℕ → ι → K}
    (hx : ∀ k, x (k + 1) = G.step (x k) (φ k))
    (hφ : ∀ k i, InSector (c.a i) (c.b i) ((G.C *ᵥ x k) i) (φ k i)) (k : ℕ) (i : σ) :
    x k i ^ 2 ≤ c.rho ^ k * quadForm c.P (x 0) / c.eps := by
  have hsq : x k i ^ 2 ≤ x k ⬝ᵥ x k := by
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have : 0 ≤ ∑ j ∈ Finset.univ.erase i, x k j * x k j :=
      Finset.sum_nonneg fun j _ => mul_self_nonneg _
    nlinarith
  rw [le_div_iff₀ h.1]
  calc x k i ^ 2 * c.eps ≤ c.eps * (x k ⬝ᵥ x k) := by nlinarith [h.1]
    _ ≤ quadForm c.P (x k) := h.lower _
    _ ≤ c.rho ^ k * quadForm c.P (x 0) := h.decay hx hφ k

/-- **Per-state bound**: with `Pinv` the inverse of `P` (`P · Pinv = 1`),
`x[k]ᵢ² ≤ (P⁻¹)ᵢᵢ ρᵏ V(x[0])`, tighter than `sq_le` for most states. -/
theorem Valid.sq_le_inv (h : c.Valid G) {Pinv : Matrix σ σ K} (hG : c.P * Pinv = 1)
    {x : ℕ → σ → K} {φ : ℕ → ι → K} (hx : ∀ k, x (k + 1) = G.step (x k) (φ k))
    (hφ : ∀ k i, InSector (c.a i) (c.b i) ((G.C *ᵥ x k) i) (φ k i)) (k : ℕ) (i : σ) :
    x k i ^ 2 ≤ Pinv i i * (c.rho ^ k * quadForm c.P (x 0)) :=
  (sq_le_inv_mul_quadForm h.symm h.quadForm_nonneg hG (x k) i).trans
    (mul_le_mul_of_nonneg_left (h.decay hx hφ k) (inv_diag_nonneg h.quadForm_nonneg hG i))

/-- **Convergence**: every motion whose nonlinearities stay in their sectors goes to `0`. -/
theorem Valid.tendsto_zero [Archimedean K] [TopologicalSpace K] [OrderTopology K]
    (h : c.Valid G) {x : ℕ → σ → K} {φ : ℕ → ι → K}
    (hx : ∀ k, x (k + 1) = G.step (x k) (φ k))
    (hφ : ∀ k i, InSector (c.a i) (c.b i) ((G.C *ᵥ x k) i) (φ k i)) (i : σ) :
    Filter.Tendsto (fun k => x k i) Filter.atTop (nhds 0) := by
  set C := quadForm c.P (x 0) / c.eps
  have hC : Filter.Tendsto (fun k : ℕ => C * c.rho ^ k) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h.2.1 h.2.2.1).const_mul C
  have hsq : Filter.Tendsto (fun k => x k i ^ 2) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC
      (fun k => sq_nonneg _) fun k => ?_
    have := h.sq_le hx hφ k i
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

end SectorCert

end Lure

/-! ### The checker's definitions are the model's -/

namespace LureQ

variable {n m : ℕ}

/-- The Lur'e system over `ℚ` with the same matrices. -/
def toLure (G : LureQ n m) : Lure ℚ (Fin n) (Fin m) := ⟨G.A, G.B, G.C⟩

/-- **The checker's sector matrix is `Lure.sectorMatrix`.** -/
theorem sectorMatrix_eq (G : LureQ n m) (P : Fin n → Fin n → ℚ) (rho : ℚ)
    (tau a b : Fin m → ℚ) :
    G.sectorMatrix P rho tau a b = MatQ.ofMat (Lure.sectorMatrix G.toLure P rho tau a b) := by
  simp only [LureQ.sectorMatrix, MatQ.memo_eq, MatQ.mul_eq, MatQ.transpose_eq, MatQ.diagonal_eq,
    MatQ.add_eq, MatQ.sub_eq, MatQ.smul_eq, MatQ.neg_eq, MatQ.fromBlocks_eq]
  rfl

end LureQ

namespace SectorCertQ

variable {n m : ℕ}

/-- The sector certificate over `ℚ` with the same entries. -/
def toCert (c : SectorCertQ n m) : Lure.SectorCert (Fin n) (Fin m) ℚ :=
  { P := c.P, eps := c.eps, rho := c.rho, tau := c.tau, a := c.a, b := c.b, L₁ := c.L₁,
    D₁ := c.D₁, L₂ := c.L₂, D₂ := c.D₂ }

/-- **The checker's validity is the model's.** -/
theorem valid_iff {G : LureQ n m} {c : SectorCertQ n m} :
    c.Valid G ↔ c.toCert.Valid G.toLure := by
  simp only [SectorCertQ.Valid, Lure.SectorCert.Valid, toCert, LureQ.sectorMatrix_eq,
    MatQ.sub_eq, MatQ.smul_eq, MatQ.one_eq, MatQ.psdCert_iff, MatQ.nonneg_iff]

end SectorCertQ

end Englib
