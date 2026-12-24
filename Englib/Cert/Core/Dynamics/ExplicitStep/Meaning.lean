/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Dynamics.ExplicitStep
public import Englib.Core.Dynamics.CentralDifference

/-!
# What a verified `explicit-step` certificate means

With `K` the symmetric stiffness of the entries (`CentralDiff.stiff`) and `M` the diagonal
matrix of the lumped masses:
* there is `Λ` with `Δt² Λ < 4` and `xᵀ K x ≤ Λ xᵀ M x` for every `x`
  (`VerifiedExplicitStep.bound`);
* every natural mode `K φ = λ M φ` has `Δt² λ < 4` (`VerifiedExplicitStep.modes`);
* if `K` is positive semidefinite, every solution of the central difference scheme has its
  steps `uₖ₊₁ − uₖ` bounded, in the mass norm, by one constant for all `k`
  (`VerifiedExplicitStep.stable`): the scheme does not blow up.
-/

@[expose] public section

namespace Englib.Cert

open Englib.CentralDiff Matrix

namespace VerifiedExplicitStep

variable (V : VerifiedExplicitStep)

/-- **A bound on the highest frequency within the step's limit.** -/
theorem bound : ∃ Λ : ℝ, (V.dt : ℝ) ^ 2 * Λ < 4 ∧ ∀ x : Fin V.mass.size → ℝ,
    bil (stiff V.entries) x x ≤ Λ * bil (lumped (massR V.mass)) x x :=
  stepOk_bound V.ok

/-- **Every natural mode is within the step's limit**: `Δt² λ < 4`. -/
theorem modes {φ : Fin V.mass.size → ℝ} (hφ : φ ≠ 0) {lam : ℝ}
    (h : stiff V.entries *ᵥ φ = lam • (lumped (massR V.mass) *ᵥ φ)) : (V.dt : ℝ) ^ 2 * lam < 4 :=
  stepOk_modes V.ok hφ h

/-- **The scheme is stable** (for a positive semidefinite stiffness): the steps of every
solution stay bounded. -/
theorem stable (hpsd : ∀ x, 0 ≤ bil (stiff (n := V.mass.size) V.entries) x x)
    (u : ℕ → Fin V.mass.size → ℝ)
    (hu : ∀ k, Step (lumped (massR V.mass)) (stiff V.entries) V.dt (u k) (u (k + 1)) (u (k + 2))) :
    ∃ C : ℝ, ∀ k, bil (lumped (massR V.mass)) (u (k + 1) - u k) (u (k + 1) - u k) ≤ C :=
  stepOk_stable V.ok hpsd u hu

end VerifiedExplicitStep

end Englib.Cert
