/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.FiniteElement.NonlinearTriError
public import Englib.Core.FiniteElement.TriLaw
public import Englib.Core.FiniteElement.TriCover

/-!
# NonlinearTriError: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedNonlinearTri.error_le`.
* `Cert.VerifiedNonlinearTri.energy_within`.
* `Cert.VerifiedNonlinearTri.integral_union`.
-/

@[expose] public section

open Englib.Run Englib.Cert MeasureTheory

namespace Englib.Cert

/-- The bound, in the model's words: `η² ≤ tol²`. -/
theorem VerifiedNonlinearTri.bound' (V : VerifiedNonlinearTri) : V.L.mesh.eta2 ≤ V.tol ^ 2 :=
  V.L.mesh.eta2_le_eta2Up.trans (V.L.mesh.eta2Par_eq ▸ V.bound)

/-- **The error is at most `tol²`**: for every solution `u` of the model with the materials
(`HyperTri.LawSol`: continuous on each triangle, with a slope of finite energy, `u = g` on the fixed
sides, and the model holding in the weak sense), `Σ ∫ m |∇u − ∇u_h|² ≤ tol²` over the triangles. -/
theorem VerifiedNonlinearTri.error_le (V : VerifiedNonlinearTri) (S : HyperTri.LawSol V.L) :
    S.energy ≤ (V.tol : ℝ) ^ 2 :=
  (S.energy_le V.ok).trans (by exact_mod_cast V.bound')

/-- **The total energy lies in `[lo, hi]`**: for every solution `u` of the model,
`lo ≤ Σ ∫ (W(|∇u|²) − F · ∇u − f u) ≤ hi`, with `W(s) = ½ ∫₀ˢ ν`. -/
theorem VerifiedNonlinearTri.energy_within (V : VerifiedNonlinearTri) (E : VerifiedEnergyRange V)
    (S : HyperTri.LawSol V.L) : (E.lo : ℝ) ≤ S.pot ∧ S.pot ≤ E.hi := by
  have h := S.pot_within V.ok V.bound'
  have h1 : (E.lo : ℝ) ≤ ((V.L.potDown - V.tol ^ 2 / 2 : ℚ) : ℝ) := by exact_mod_cast E.range.1
  have h2 : (V.L.potUp : ℝ) ≤ E.hi := by exact_mod_cast E.range.2
  exact ⟨h1.trans h.1, h.2.trans h2⟩

/-- **The triangles do not overlap**: two of them meet on a set of zero area, so a sum of
integrals over the triangles is the integral over the region they make up. -/
theorem VerifiedNonlinearTri.integral_union (V : VerifiedNonlinearTri) {f : ℝ × ℝ → ℝ}
    (hf : ∀ k < V.L.mesh.n, IntegrableOn f (V.L.mesh.T k)) :
    ∫ z in V.L.mesh.region, f z = ∑ k ∈ Finset.range V.L.mesh.n, ∫ z in V.L.mesh.T k, f z :=
  V.L.mesh.integral_union (V.L.mesh.sepOk_of_sepFast (V.L.mesh.sepFastQ_eq ▸ V.sep)) hf

end Englib.Cert
