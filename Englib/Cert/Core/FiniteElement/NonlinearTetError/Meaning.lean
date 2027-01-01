/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.FiniteElement.NonlinearTetError
public import Englib.Core.FiniteElement.TetLawGoal
public import Englib.Core.FiniteElement.TetCover

/-!
# NonlinearTetError: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedNonlinearTet.size_le`.
* `Cert.VerifiedNonlinearTet.integral_union`.
* `Cert.VerifiedNonlinearTetGoal.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert MeasureTheory

namespace Englib.Cert

/-- **The error is at most `tol²`**: for every solution `u` of the model with coefficients that
depend on `u` (`HyperTet.LawSol`: continuous on each tetrahedron, with a slope of finite energy,
`u = g` on the fixed faces, and the model holding in the weak sense),
`Σ ∫ (m |∇u − ∇u_h|² + c (u − u_h)²) ≤ tol²` over the tetrahedra; on the left, each face that
exchanges with its surroundings adds half of its coefficient times the average of `(u − u_h)²`. -/
theorem VerifiedNonlinearTet.size_le (V : VerifiedNonlinearTet) (S : HyperTet.LawSol V.L) :
    S.size ≤ (V.tol : ℝ) ^ 2 :=
  (S.size_le V.ok).trans (by exact_mod_cast V.bound)

/-- **The tetrahedra do not overlap**: two of them meet on a set of zero volume, so a sum of
integrals over the tetrahedra is the integral over the solid they make up. -/
theorem VerifiedNonlinearTet.integral_union (V : VerifiedNonlinearTet) {f : ℝ × ℝ × ℝ → ℝ}
    (hf : ∀ k < V.L.mesh.n, IntegrableOn f (V.L.mesh.T k)) :
    ∫ z in V.L.mesh.region, f z = ∑ k ∈ Finset.range V.L.mesh.n, ∫ z in V.L.mesh.T k, f z :=
  V.L.mesh.integral_union (V.L.mesh.sepOk_of_coverOk V.cover) hf

/-- **The quantity of interest lies in `[lo, hi]`**, for every solution `u` of the model with
coefficients that depend on `u`: `Σ ∫ weight · u` over the tetrahedra, plus each `faceWeight` times
the average of `u` on its face. -/
theorem VerifiedNonlinearTetGoal.within (G : VerifiedNonlinearTetGoal)
    (S : HyperTet.LawSol G.V.L) : (G.lo : ℝ) ≤ S.goal G.D ∧ S.goal G.D ≤ G.hi := by
  have h := S.goal_near G.D G.V.ok G.ok G.pos.1 G.pos.2 G.V.bound G.bound
  have hr := G.range
  have r1 : (G.lo : ℝ) ≤ (G.V.L.mesh.goalEst (G.V.L.weight G.D) : ℝ) -
      G.V.L.goalHalf G.D G.V.tol G.tolD := by
    exact_mod_cast hr.1.trans (sub_le_sub_right (G.V.L.mesh.goalDownPar_le _) _)
  have r2 : (G.V.L.mesh.goalEst (G.V.L.weight G.D) : ℝ) +
      G.V.L.goalHalf G.D G.V.tol G.tolD ≤ G.hi := by
    exact_mod_cast (add_le_add_left (G.V.L.mesh.le_goalUpPar _) _).trans hr.2
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

end Englib.Cert
