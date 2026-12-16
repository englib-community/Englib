/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Automotive.CrashPulse
public import Englib.Automotive.CrashPulse

/-!
# Crash pulse certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCrashPulse.gentle`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The pulse is at most as hard as claimed**, and so with any longer crush. -/
theorem VerifiedCrashPulse.gentle (V : VerifiedCrashPulse) {s' : ℚ} (h : V.s ≤ s') :
    CrashPulse.deceleration V.v s' ≤ V.amax :=
  (CrashPulse.deceleration_anti V.ok.1 h).trans V.ok.2

end Englib.Cert
