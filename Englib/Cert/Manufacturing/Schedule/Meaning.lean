/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Manufacturing.Schedule
public import Englib.Manufacturing.Schedule

/-!
# Schedule certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedSchedule.shortest`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **No plan is shorter.** -/
theorem VerifiedSchedule.shortest (V : VerifiedSchedule) {s : Fin V.n → ℚ} {f : ℚ}
    (hs : V.project.Feasible s f) : V.finish ≤ f := Industrial.Project.shortest V.ok hs

end Englib.Cert
