/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Chemical.Equilibrium
public import Englib.Chemical.Equilibrium

/-!
# Equilibrium certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedChemicalEquilibrium.mem`.
* `Cert.VerifiedChemicalEquilibrium.exists_eq`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **Every equilibrium lies in the bracket.** -/
theorem VerifiedChemicalEquilibrium.mem (V : VerifiedChemicalEquilibrium) {x : ℝ}
    (hx : ∀ i, 0 ≤ Equilibrium.amount V.data.startReal V.data.reactant V.data.product x i)
    (he : Equilibrium.residual V.data.startReal V.data.reactant V.data.product V.data.constant x =
      0) : V.data.lo ≤ x ∧ x ≤ V.data.hi := by
  have h_V_ok := V.ok
  simp only [Englib.Equilibrium.Bracket.CheckQ_eq] at h_V_ok
  exact Equilibrium.Bracket.mem h_V_ok hx he

end Englib.Cert

namespace Englib.Cert


/-- **There is an equilibrium** in the bracket. -/
theorem VerifiedChemicalEquilibrium.exists_eq (V : VerifiedChemicalEquilibrium) :
    ∃ x : ℝ, V.data.lo ≤ x ∧ x ≤ V.data.hi ∧ Equilibrium.residual V.data.startReal
      V.data.reactant V.data.product V.data.constant x = 0 := by
  have h_V_ok := V.ok
  simp only [Englib.Equilibrium.Bracket.CheckQ_eq] at h_V_ok
  exact Equilibrium.Bracket.exists_eq h_V_ok

end Englib.Cert
