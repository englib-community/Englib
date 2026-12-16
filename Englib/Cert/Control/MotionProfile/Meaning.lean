/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.MotionProfile
public import Englib.Control.MotionProfile

/-!
# Motion profile certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedMotionProfile.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The move has a cruise phase and ends within `T`.** -/
theorem VerifiedMotionProfile.within (V : VerifiedMotionProfile) :
    0 ≤ MotionProfile.cruise V.d V.v V.a ∧ V.d / V.v + V.v / V.a ≤ V.T := by
  refine ⟨(MotionProfile.cruise_nonneg_iff V.ok.1 V.ok.2.1).2 V.ok.2.2.1, ?_⟩
  rw [← MotionProfile.time_cruise V.ok.2.1.ne']
  exact V.ok.2.2.2

end Englib.Cert
