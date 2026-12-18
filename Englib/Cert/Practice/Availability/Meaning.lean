/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Practice.Availability
public import Englib.Practice.Availability

/-!
# Availability certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedAvailability.enough`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The system works at least the target share of the time.** -/
theorem VerifiedAvailability.enough (V : VerifiedAvailability) :
    V.target ≤ Availability.system (fun i => Availability.unit (V.mtbf i) (V.mttr i)) V.c := by
  have h_V_ok := V.ok
  simp only [Englib.Availability.CheckQ_eq] at h_V_ok
  exact (Availability.target_le h_V_ok).1

end Englib.Cert
