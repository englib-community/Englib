/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Linear.SparseSystem
public import Englib.Core.Linear.SparseSolve

/-!
# Sparse system certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedSparseSystem.exact`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The exact solution exists; every solution `u` of `K u = f` (with `K` the rows over their
denominator) is within its limits (`|uᵢ| ≤ limᵢ`) and within `|r| / μ` of `v` in every entry
(stated squared: `μ² (uᵢ − vᵢ)² ≤ |r|²`).** -/
theorem VerifiedSparseSystem.exact (V : VerifiedSparseSystem) :
    (∃ u, SparseSolve.Solves V.I.K V.I.dK V.I.f u) ∧
      ∀ u, SparseSolve.Solves V.I.K V.I.dK V.I.f u → ∀ i < V.I.K.size,
        V.μ * V.μ * ((u i - V.I.v i) * (u i - V.I.v i)) ≤
          SparseSolve.sqn V.I.K.size (SparseSolve.resid V.I.K V.I.dK V.I.f V.I.v) ∧
        |u i| ≤ V.I.lim i :=
  SparseSolve.solveOk_sound V.ok

end Englib.Cert
