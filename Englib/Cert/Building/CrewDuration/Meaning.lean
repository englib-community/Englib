/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Building.CrewDuration
public import Englib.Building.Crew

/-!
# Crew duration certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCrewDuration.done`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The work is done within the time claimed**, with these crews and any more. -/
theorem VerifiedCrewDuration.done (V : VerifiedCrewDuration) {m : ℚ} (h : V.n ≤ m) :
    Crew.duration V.Q m V.p ≤ V.T :=
  (Crew.duration_anti V.ok.1 V.ok.2.1 V.ok.2.2.1 h).trans V.ok.2.2.2

end Englib.Cert
