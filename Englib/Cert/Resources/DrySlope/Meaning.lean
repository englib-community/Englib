/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Resources.DrySlope
public import Englib.Resources.Geomechanics.Slope

/-!
# Dry infinite slope certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedDrySlope.stands`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The slope stands**: its safety factor is at least 1. -/
theorem VerifiedDrySlope.stands (V : VerifiedDrySlope) : 1 ≤ Slope.safety 0 V.gam V.z V.mu V.s :=
  (Slope.stable_iff V.ok.1 V.ok.2.1).2 V.ok.2.2

end Englib.Cert
