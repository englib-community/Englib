/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Manufacturing.BuildTime
public import Englib.Manufacturing.Additive

/-!
# Additive build time certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedBuildTime.fits`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The build takes at most the time claimed**, and its layers cover the part. -/
theorem VerifiedBuildTime.fits (V : VerifiedBuildTime) :
    Additive.buildTime V.h V.t V.tau ≤ V.T ∧ V.h ≤ Additive.layers V.h V.t * V.t :=
  ⟨V.ok.2, Additive.layers_cover V.ok.1⟩

end Englib.Cert
