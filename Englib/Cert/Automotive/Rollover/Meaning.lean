/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Automotive.Rollover
public import Englib.Automotive.Rollover

/-!
# Static rollover threshold certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedRolloverThreshold.no_lift`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Up to the lateral acceleration claimed the inner wheels stay down.** -/
theorem VerifiedRolloverThreshold.no_lift (V : VerifiedRolloverThreshold) {x : ℚ} (hx : x ≤ V.a) :
    x * V.h ≤ V.g * V.t / 2 :=
  Rollover.no_lift V.ok.1 (hx.trans V.ok.2)

end Englib.Cert
