/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Aerospace.StallSpeed
public import Englib.Aerospace.StallSpeed

/-!
# Stall certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedStall.above_stall`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The speed is above the stall speed: `V² ≥ 2 W / (ρ S C_L)`.** -/
theorem VerifiedStall.above_stall (V : VerifiedStall) :
    StallSpeed.stallSq V.W V.ρ V.S V.CL ≤ V.v ^ 2 :=
  (StallSpeed.carries_iff V.ok.1 V.ok.2.1 V.ok.2.2.1).1 V.ok.2.2.2

end Englib.Cert
