/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.FiniteElement.ElasticBrickError
public import Englib.Core.FiniteElement.ElasBrick

/-!
# ElasticBrickError: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedElasticBrick.energy_le`: **the energy of the error is at most `tol²`**.
-/

@[expose] public section

open Englib.Run Englib.Cert MeasureTheory

namespace Englib.Cert

/-- The checks of the bricks, in the model's words. -/
theorem VerifiedElasticBrick.ok' (V : VerifiedElasticBrick) : V.M.ok = true :=
  V.M.okPar_eq ▸ V.ok

/-- The bound, in the model's words: `η² ≤ tol²`. -/
theorem VerifiedElasticBrick.bound' (V : VerifiedElasticBrick) : V.M.eta2 ≤ V.tol ^ 2 :=
  V.M.eta2_le_eta2Up.trans (V.M.eta2Par_eq ▸ V.bound)

/-- **The energy of the error is at most `tol²`**: for every true displacement `u` of the model
(`ElasBrick.Sol`: each part continuous on each brick and smooth inside it, with strains of
finite energy, `u = g` where fixed, and the principle of virtual work holding),
`Σ ∫ ε(u − u_h) · C ε(u − u_h) ≤ tol²` over the bricks. -/
theorem VerifiedElasticBrick.energy_le (V : VerifiedElasticBrick) (S : ElasBrick.Sol V.M) :
    S.energy ≤ (V.tol : ℝ) ^ 2 :=
  (S.energy_le V.ok').trans (by exact_mod_cast V.bound')

end Englib.Cert
