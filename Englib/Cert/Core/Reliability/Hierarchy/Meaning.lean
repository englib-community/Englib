/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Reliability.Hierarchy
public import Englib.Core.Reliability.Hierarchy

/-!
# Capacity design: what a verified certificate means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCapacityDesign.within_parts`, `Cert.VerifiedCapacityDesign.fuses_reach`.
-/

@[expose] public section

open Englib.Hierarchy

namespace Englib.Cert.VerifiedCapacityDesign

variable (V : VerifiedCapacityDesign)

/-- **Every protected part holds whatever the fuses carry, up to their overstrength.** -/
theorem within_parts {x : Fin V.f → ℚ} (hx : V.D.Within x) :
    ∀ P ∈ V.D.parts, P.lo ≤ P.demand x ∧ P.demand x ≤ P.hi :=
  V.D.within_parts V.ok hx

/-- **The fuses can all reach their strength first**, with every protected part holding. -/
theorem fuses_reach {x : Fin V.f → ℚ}
    (hx : ∀ k, (V.D.fuses k).lo ≤ x k ∧ x k ≤ (V.D.fuses k).hi) :
    ∀ P ∈ V.D.parts, P.lo ≤ P.demand x ∧ P.demand x ≤ P.hi :=
  V.D.fuses_reach V.ok hx

end Englib.Cert.VerifiedCapacityDesign
