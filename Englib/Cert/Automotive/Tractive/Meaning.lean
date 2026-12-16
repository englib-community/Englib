/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Automotive.Tractive
public import Englib.Automotive.Gearing

/-!
# Tractive force certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedTractive.force_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The force at the wheels is at least the claim**, with this ratio and any higher one. -/
theorem VerifiedTractive.force_ge (V : VerifiedTractive) {G' : ℚ} (h : V.G ≤ G') :
    V.F ≤ Gearing.force V.T G' V.eta V.r :=
  V.ok.2.2.2.2.trans (Gearing.force_mono V.ok.1 V.ok.2.1 V.ok.2.2.2.1 h)

end Englib.Cert
