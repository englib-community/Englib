/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.FiniteElement.PlaneCollapse
public import Englib.Core.FiniteElement.TriCollapse
public import Englib.Core.FiniteElement.TriCover

/-!
# PlaneCollapse: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedPlaneCollapse.carries`.
* `Cert.VerifiedPlaneCollapse.collapses`.
* `Cert.VerifiedPlaneCollapse.le_factors`.
-/

@[expose] public section

open Englib.Run Englib.Cert Englib.TriCollapse

namespace Englib.Cert.VerifiedPlaneCollapse

variable (V : VerifiedPlaneCollapse)

/-- **A stress field in balance with the loads and within the strength exists at the lower
factor**: by the lower bound theorem of limit analysis, a ductile body carries it. -/
theorem carries {L : VerifiedPlaneLower V.M} (_ : V.lower = some L) :
    Nonempty (Field V.M L.factor) :=
  V.M.nonempty_field L.ok

/-- **No stress field exists above the upper factor**. -/
theorem collapses {U : VerifiedPlaneUpper V.M} (_ : V.upper = some U) {lam : ℝ}
    (F : Field V.M lam) : lam ≤ U.factor :=
  F.le_of_upperOk U.velocity U.ok

/-- The lower factor is at most the upper one. -/
theorem le_factors {L : VerifiedPlaneLower V.M} {U : VerifiedPlaneUpper V.M}
    (hL : V.lower = some L) (hU : V.upper = some U) : L.factor ≤ U.factor := by
  obtain ⟨F⟩ := V.carries hL
  exact_mod_cast V.collapses hU F

end Englib.Cert.VerifiedPlaneCollapse
