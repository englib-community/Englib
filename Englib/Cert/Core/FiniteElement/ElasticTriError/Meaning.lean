/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.FiniteElement.ElasticTriError
public import Englib.Core.FiniteElement.ElasTri
public import Englib.Core.FiniteElement.TriCover

/-!
# ElasticTriError: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedElasticTri.energy_le`: **the energy of the error is at most `tol²`**.
* `Cert.VerifiedElasticTri.integral_union`: the triangles do not overlap.
-/

@[expose] public section

open Englib.Run Englib.Cert MeasureTheory

namespace Englib.Cert

/-- The checks of the mesh, in the model's words. -/
theorem VerifiedElasticTri.ok' (V : VerifiedElasticTri) : V.M.ok = true :=
  V.M.okPar_eq ▸ V.ok

/-- The bound, in the model's words: `η² ≤ tol²`. -/
theorem VerifiedElasticTri.bound' (V : VerifiedElasticTri) : V.M.eta2 ≤ V.tol ^ 2 :=
  V.M.eta2_le_eta2Up.trans (V.M.eta2Par_eq ▸ V.bound)

/-- **The energy of the error is at most `tol²`**: for every true displacement `u` of the model
(`ElasTri.Sol`: each part continuous on each triangle, with strains of finite energy, `u = g`
where fixed, and the principle of virtual work holding),
`Σ ∫ ε(u − u_h) · C ε(u − u_h) ≤ tol²` over the triangles. -/
theorem VerifiedElasticTri.energy_le (V : VerifiedElasticTri) (S : ElasTri.Sol V.M) :
    S.energy ≤ (V.tol : ℝ) ^ 2 :=
  (S.energy_le V.ok').trans (by exact_mod_cast V.bound')

/-- **The triangles do not overlap**: two of them meet on a set of zero area, so a sum of
integrals over the triangles is the integral over the region they make up. -/
theorem VerifiedElasticTri.integral_union (V : VerifiedElasticTri) {f : ℝ × ℝ → ℝ}
    (hf : ∀ k < V.M.n, IntegrableOn f (V.M.T k)) :
    ∫ z in V.M.shape.region, f z = ∑ k ∈ Finset.range V.M.n, ∫ z in V.M.T k, f z :=
  V.M.shape.integral_union (V.M.shape.sepOk_of_sepFast (V.M.shape.sepFastQ_eq ▸ V.sep)) hf

end Englib.Cert
