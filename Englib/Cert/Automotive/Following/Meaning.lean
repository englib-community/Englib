/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Automotive.Following
public import Englib.Automotive.Following

/-!
# Following distance certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedFollowing.no_collision`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The car behind stops before the car in front does.** -/
theorem VerifiedFollowing.no_collision (V : VerifiedFollowing) (x : ℚ) :
    Following.stopAt x V.v V.t V.aF ≤ Following.stopAt (x + V.g) V.v 0 V.aL :=
  Following.no_collision V.ok.1 V.ok.2.1 (by linarith [V.ok.2.2])

end Englib.Cert
