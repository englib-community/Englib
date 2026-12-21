/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.SparseModel
public import Englib.Core.SparseModel

/-!
# Sparse model certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedSparseModel.fits'`.
* `Cert.VerifiedSparseModel.no_fit`.
* `Cert.VerifiedSparseModel.irreducible'`.
* `Cert.VerifiedSparseModel.sparsest'`.
-/

@[expose] public section

open Finset Englib.SparseModel

namespace Englib.Cert

namespace VerifiedSparseModel

variable (V : VerifiedSparseModel)

/-- **The model is within the tolerance at every point.** -/
theorem fits' (j : Fin V.N) : |V.problem.value V.coef j - V.problem.y j| ≤ V.problem.eps := by
  rw [← Rat.abs_eq_abs]; exact V.fits j

/-- **No model using only the terms of an excluded set fits.** -/
theorem no_fit {e} (he : e ∈ V.excluded) {ξ : Fin V.p → ℚ} (hξ : ∀ i, ξ i ≠ 0 → i ∈ e.1) :
    ¬ V.problem.Fits ξ :=
  (V.excludes e he).not_fits hξ

/-- **Irreducible** (claims `irreducible` and `sparsest`): a model that fits using only terms
of the model uses every one of them. -/
theorem irreducible' (hl : V.level ≠ 0) {ξ : Fin V.p → ℚ} (hf : V.problem.Fits ξ)
    (hs : ∀ i, ξ i ≠ 0 → V.coef i ≠ 0) : ∀ k, V.coef k ≠ 0 → ξ k ≠ 0 :=
  V.problem.irreducible V.excludes (fun k hk => V.irreducible hl k hk) hf hs

/-- **Sparsest** (claim `sparsest`): every model that fits has at least as many terms as the
model. -/
theorem sparsest' (hl : V.level = 2) {ξ : Fin V.p → ℚ} (hf : V.problem.Fits ξ) :
    (univ.filter fun i => V.coef i ≠ 0).card ≤ (univ.filter fun i => ξ i ≠ 0).card := by
  rw [← support_length, ← support_length]
  exact V.problem.sparsest V.excludes (V.sparsest hl) hf

end VerifiedSparseModel

end Englib.Cert
