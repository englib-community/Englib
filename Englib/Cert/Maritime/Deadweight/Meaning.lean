/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Maritime.Deadweight
public import Englib.Maritime.Deadweight

/-!
# Deadweight certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedDeadweight.fits`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Lightship, consumables and cargo weigh at most the displacement.** -/
theorem VerifiedDeadweight.fits (V : VerifiedDeadweight) : V.L + V.w + V.x ≤ V.Δ :=
  Deadweight.fits_iff.1 V.ok

end Englib.Cert
