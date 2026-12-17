/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Control.InvariantEllipsoid
public import Englib.Control.InvariantEllipsoid.Switched.Defs

/-!
# Invariant ellipsoids for switched systems with disturbances

A closed loop that changes at every step among several modes,
`x[k+1] = A_{s(k)} x[k] + B_{s(k)} w[k]` (a payload picked up and dropped, a command that
arrives one or two samples late, operating points), with a disturbance `|w[k]|² ≤ μ`. One
ellipsoid `xᵀ P x ≤ 1` is certified for **every** switching sequence: the motion never leaves
it, and every named limit `(h · x)² ≤ b²` holds in it, whatever the mode at each step.

The certificate is that of `Englib.Control.InvariantEllipsoid` with one invariance matrix per
mode, all with the same `P`, `λ` and `κ`:
`[[λ P − A_mᵀPA_m, −A_mᵀPB_m], [·, κ I − B_mᵀPB_m]] ≽ 0` for every mode `m`.

## Main definitions

* `StateSpace.SwitchedInvariantEllipsoidCert`, `.Valid` (decidable over `ℚ`).
* `StateSpace.SwitchedInvariantEllipsoidCert.toCert`: the part for one mode.

## Main statements

* `SwitchedInvariantEllipsoidCertQ.valid_iff`: the checker's certificate (over `Rat`, without
  Mathlib) is valid exactly when the model's is.
* `SwitchedInvariantEllipsoidCert.Valid.traj_le`: from `V(x[0]) ≤ 1`, for every switching
  sequence and every disturbance with `|w[k]|² ≤ μ`, `V(x[k]) ≤ 1` at every step.
* `SwitchedInvariantEllipsoidCert.Valid.limit_le`: then `(h_j · x[k])² ≤ b_j²`.

## Implementation notes

A common `P` is sufficient, not necessary; when none exists, slow switching may still be
safe (`Englib.Core.Dynamics.Lyapunov.DwellTime`, without disturbance). As in the one-mode
case, nothing is claimed outside the ellipsoid.

## Tags

switched system, invariant ellipsoid, bounded disturbance, actuator saturation, jitter

## Summary

- Contents: the same for a closed loop that changes among several modes at every step, with
  disturbances
- Results: **the ellipsoid and every limit hold for every switching sequence**

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

open Matrix

namespace Englib

namespace StateSpace

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {σ ι μ β : Type} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]

/-- A common invariant-ellipsoid certificate for the modes `G m` (see the module docstring):
the data of `InvariantEllipsoidCert`, with one invariance factorisation per mode. -/
structure SwitchedInvariantEllipsoidCert (μ σ ι β K : Type) where
  /-- The ellipsoid matrix: the region is `xᵀ P x ≤ 1`. -/
  P : Matrix σ σ K
  /-- The decay factor `λ` per step, in every mode. -/
  lam : K
  /-- The weight `κ` of the disturbance. -/
  kappa : K
  /-- The bound `μ` on `|w|²` at each step. -/
  mu : K
  /-- Factor of each mode's invariance matrix. -/
  L : μ → Matrix (σ ⊕ ι) (σ ⊕ ι) K
  /-- Diagonal for each mode's invariance matrix. -/
  D : μ → σ ⊕ ι → K
  /-- The rows `h_j` of the limits. -/
  H : β → σ → K
  /-- The bounds `b_j²`. -/
  b2 : β → K
  /-- Factors of the limit matrices. -/
  Lb : β → Matrix (Unit ⊕ σ) (Unit ⊕ σ) K
  /-- Diagonals for the limit matrices. -/
  Db : β → Unit ⊕ σ → K

namespace SwitchedInvariantEllipsoidCert

/-- The part of the certificate for the mode `m`: an ordinary invariant-ellipsoid
certificate. -/
def toCert (c : SwitchedInvariantEllipsoidCert μ σ ι β K) (m : μ) :
    InvariantEllipsoidCert σ ι β K :=
  ⟨c.P, c.lam, c.kappa, c.mu, c.L m, c.D m, c.H, c.b2, c.Lb, c.Db⟩

/-- Validity: every mode's part is a valid invariant-ellipsoid certificate for that mode. -/
def Valid (G : μ → StateSpace K σ ι ι)
    (c : SwitchedInvariantEllipsoidCert μ σ ι β K) : Prop :=
  ∀ m, (c.toCert m).Valid (G m)

instance [Fintype β] [Fintype μ] (G : μ → StateSpace K σ ι ι)
    (c : SwitchedInvariantEllipsoidCert μ σ ι β K) : Decidable (c.Valid G) :=
  by unfold Valid; infer_instance

variable {G : μ → StateSpace K σ ι ι}
variable {c : SwitchedInvariantEllipsoidCert μ σ ι β K}

/-- **The ellipsoid is invariant under every switching sequence**: if
`x[k+1] = A_{s(k)} x[k] + B_{s(k)} w[k]` with `|w[k]|² ≤ μ` and `V(x[0]) ≤ 1`, then
`V(x[k]) ≤ 1` for every `k`. -/
theorem Valid.traj_le (h : c.Valid G) {s : ℕ → μ} {x : ℕ → σ → K} {w : ℕ → ι → K}
    (hx : ∀ k, x (k + 1) = (G (s k)).step (x k) (w k)) (hw : ∀ k, w k ⬝ᵥ w k ≤ c.mu)
    (h0 : quadForm c.P (x 0) ≤ 1) (k : ℕ) : quadForm c.P (x k) ≤ 1 := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    rw [hx k]
    exact (h (s k)).step_inv (c := c.toCert (s k)) ih (hw k)

/-- **The limits hold under every switching sequence**: under the same conditions,
`(h_j · x[k])² ≤ b_j²` for every limit `j` and every step `k`. -/
theorem Valid.limit_le (h : c.Valid G) {s : ℕ → μ} {x : ℕ → σ → K}
    {w : ℕ → ι → K} (hx : ∀ k, x (k + 1) = (G (s k)).step (x k) (w k))
    (hw : ∀ k, w k ⬝ᵥ w k ≤ c.mu) (h0 : quadForm c.P (x 0) ≤ 1) (j : β) (k : ℕ) :
    (c.H j ⬝ᵥ x k) ^ 2 ≤ c.b2 j := by
  obtain ⟨hb, hN⟩ := (h (s 0)).2.2.2.2 j
  have h1 := sq_le_of_limitMatrix hN hb (x k)
  simp only [toCert] at hb h1
  have h2 := h.traj_le hx hw h0 k
  nlinarith [mul_le_mul_of_nonneg_left h2 hb.le]

/-- **One step for every closed loop in the hull of the modes**: if `(M, N)` is in the convex
hull of the pairs `(A_m, B_m)` (uncertain parameters within their bounds), then from
`xᵀPx ≤ 1` and `|w|² ≤ μ`, `(M x + N w)ᵀ P (M x + N w) ≤ 1`. The limit `j₀` makes `P`
positive semidefinite. -/
theorem Valid.step_inv_of_mem_convexHull (h : c.Valid G) (j₀ : β) {M : Matrix σ σ K}
    {N : Matrix σ ι K} (hMN : (M, N) ∈ convexHull K (Set.range fun m => ((G m).A, (G m).B)))
    {x : σ → K} {w : ι → K} (hx : quadForm c.P x ≤ 1) (hw : w ⬝ᵥ w ≤ c.mu) :
    quadForm c.P (M *ᵥ x + N *ᵥ w) ≤ 1 := by
  obtain ⟨_, m₀, -⟩ := convexHull_nonempty_iff.mp ⟨_, hMN⟩
  let f : Matrix σ σ K × Matrix σ ι K →ₗ[K] (σ → K) :=
    { toFun := fun p => p.1 *ᵥ x + p.2 *ᵥ w
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, Matrix.add_mulVec]; abel
      map_smul' := fun r p => by
        simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_mulVec, RingHom.id_apply,
          smul_add] }
  have hy : M *ᵥ x + N *ᵥ w ∈ convexHull K (f '' Set.range fun m => ((G m).A, (G m).B)) := by
    rw [← f.image_convexHull]
    exact ⟨_, hMN, rfl⟩
  refine quadForm_le_of_mem_convexHull
    (quadForm_nonneg_of_limitMatrix ((h m₀).2.2.2.2 j₀).2) ?_ hy
  rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
  exact (h m).step_inv hx hw

/-- **Robust safe operating region**: if `x[k+1] = M[k] x[k] + N[k] w[k]` with every
`(M[k], N[k])` in the convex hull of the pairs `(A_m, B_m)` (parameters within their bounds,
possibly changing at every step), `|w[k]|² ≤ μ` and `x[0]ᵀPx[0] ≤ 1`, then the limit `j`
holds at every step: `(h_j · x[k])² ≤ b_j²`. -/
theorem Valid.limit_le_of_mem_convexHull_modes (h : c.Valid G) {M : ℕ → Matrix σ σ K}
    {N : ℕ → Matrix σ ι K}
    (hMN : ∀ k, (M k, N k) ∈ convexHull K (Set.range fun m => ((G m).A, (G m).B)))
    {x : ℕ → σ → K} {w : ℕ → ι → K} (hx : ∀ k, x (k + 1) = M k *ᵥ x k + N k *ᵥ w k)
    (hw : ∀ k, w k ⬝ᵥ w k ≤ c.mu) (h0 : quadForm c.P (x 0) ≤ 1) (j : β) (k : ℕ) :
    (c.H j ⬝ᵥ x k) ^ 2 ≤ c.b2 j := by
  have hin : ∀ k, quadForm c.P (x k) ≤ 1 := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih => rw [hx k]; exact h.step_inv_of_mem_convexHull j (hMN k) ih (hw k)
  obtain ⟨_, m₀, -⟩ := convexHull_nonempty_iff.mp ⟨_, hMN 0⟩
  obtain ⟨hb, hN⟩ := (h m₀).2.2.2.2 j
  have h1 := sq_le_of_limitMatrix hN hb (x k)
  simp only [toCert] at hb h1
  nlinarith [mul_le_mul_of_nonneg_left (hin k) hb.le]

/-- **The limits hold from every start in the hull of a few**, for every switching sequence:
if every point of `S` is in the ellipsoid, the same conclusion as `Valid.limit_le` holds from
every `x[0]` in the convex hull of `S`. -/
theorem Valid.limit_le_of_mem_convexHull (h : c.Valid G) {S : Set (σ → K)}
    (hS : ∀ s ∈ S, quadForm c.P s ≤ 1) {s : ℕ → μ} {x : ℕ → σ → K}
    {w : ℕ → ι → K} (hx : ∀ k, x (k + 1) = (G (s k)).step (x k) (w k))
    (hw : ∀ k, w k ⬝ᵥ w k ≤ c.mu) (h0 : x 0 ∈ convexHull K S) (j : β) (k : ℕ) :
    (c.H j ⬝ᵥ x k) ^ 2 ≤ c.b2 j :=
  h.limit_le hx hw (quadForm_le_of_mem_convexHull
    (quadForm_nonneg_of_limitMatrix ((h (s 0)).2.2.2.2 j).2) hS h0) j k

end SwitchedInvariantEllipsoidCert

end StateSpace

/-! ### The checker's definitions are the model's -/

namespace SwitchedInvariantEllipsoidCertQ

variable {r n m k : ℕ}

/-- The certificate over `ℚ` with the same entries. -/
def toCert (c : SwitchedInvariantEllipsoidCertQ r n m k) :
    StateSpace.SwitchedInvariantEllipsoidCert (Fin r) (Fin n) (Fin m) (Fin k) ℚ :=
  ⟨c.P, c.lam, c.kappa, c.mu, c.L, c.D, c.H, c.b2, c.Lb, c.Db⟩

/-- **The checker's validity is the model's.** -/
theorem valid_iff {G : Fin r → DLTIQ n m m} {c : SwitchedInvariantEllipsoidCertQ r n m k} :
    c.Valid G ↔ c.toCert.Valid fun j => (G j).toDLTI := by
  simp only [Valid, StateSpace.SwitchedInvariantEllipsoidCert.Valid]
  exact forall_congr' fun j => InvariantEllipsoidCertQ.valid_iff

end SwitchedInvariantEllipsoidCertQ

end Englib
