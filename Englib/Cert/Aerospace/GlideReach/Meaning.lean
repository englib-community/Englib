/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Aerospace.GlideReach
public import Englib.Aerospace.Glide

/-!
# Glide reach certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedGlideReach.reaches`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The aircraft reaches the site**, from this height and any greater one. -/
theorem VerifiedGlideReach.reaches (V : VerifiedGlideReach) {h' : ℚ} (hh : V.hgt ≤ h') :
    V.d ≤ Glide.distance h' V.E :=
  V.ok.2.trans (Glide.distance_mono V.ok.1.le hh)

end Englib.Cert
