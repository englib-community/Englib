/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Automotive.Braking
public import Englib.Automotive.Braking

/-!
# Braking certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedBraking.stops`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The car stops in time.** -/
theorem VerifiedBraking.stops (V : VerifiedBraking) {v r a t : ℝ} (v0 : 0 ≤ v)
    (hv : v ≤ V.data.speed) (r0 : 0 ≤ r) (hr : r ≤ V.data.reaction)
    (ha : (V.data.slowing : ℝ) ≤ a) : v * r + Braking.travel v a t ≤ V.data.distance :=
  Braking.Design.stops V.ok v0 hv r0 hr ha

end Englib.Cert
