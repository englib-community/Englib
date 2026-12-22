/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Civil.Frame.CapacityDesign
public import Englib.Civil.Frame.CapacityDesign

/-!
# Plane frames: capacity design with demands proved from equilibrium: what a verified
certificate means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedFrameCD.holds`, `Cert.VerifiedFrameCD.demand_eq`.
-/

@[expose] public section

open Englib.Frame

namespace Englib.Cert.VerifiedFrameCD

variable (V : VerifiedFrameCD)

/-- **Every protected part holds**: in every state of the frame in equilibrium with the loads
(fixed loads, and the patterns times any factors), whose fuses (hinge moments, load factors)
are within their overstrength, the demand of every protected part is within its strengths. -/
theorem holds {s : State V.n V.m} {lam : Fin V.L.nv → ℚ} (h : V.F.Equilibrium s)
    (hL : Loaded V.L s lam) (hx : V.D.Within fun k => val s lam (V.fuseVar k)) :
    ∀ e ∈ V.D.parts.zip V.bodies, (∀ l ∈ e.1.lo, l ≤ evalT s lam e.2.2) ∧
      evalT s lam e.2.2 ≤ e.1.hi :=
  V.F.capacity_holds V.ok h hL hx

/-- Every protected part has its free body. -/
theorem length_eq : V.bodies.length = V.D.parts.length :=
  V.F.capacity_length V.ok

end Englib.Cert.VerifiedFrameCD
