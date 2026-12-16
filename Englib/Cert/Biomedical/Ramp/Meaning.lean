/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Biomedical.Ramp
public import Englib.Biomedical.Ramp

/-!
# Ramp certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedRamp.long_enough`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The ramp is at least as long as the shortest one allowed.** -/
theorem VerifiedRamp.long_enough (V : VerifiedRamp) : Ramp.minRun V.h V.s ≤ V.L :=
  (Ramp.slope_ok_iff V.ok.1 V.ok.2.1).1 V.ok.2.2

end Englib.Cert
