/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.OtherEngineering.Sprayer
public import Englib.OtherEngineering.Sprayer

/-!
# Sprayer certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedSprayer.flow_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The flow is at most `R v w`.** -/
theorem VerifiedSprayer.flow_le (V : VerifiedSprayer) : V.q ≤ V.R * (V.v * V.w) :=
  (Sprayer.rate_le_iff V.ok.1 V.ok.2.1).1 V.ok.2.2

end Englib.Cert
