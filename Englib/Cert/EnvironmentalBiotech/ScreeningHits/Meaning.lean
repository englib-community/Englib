/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.EnvironmentalBiotech.ScreeningHits
public import Englib.EnvironmentalBiotech.Screening

/-!
# Screening hit certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedScreeningHits.chance_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The chance of a hit is at least the claim**, with these samples and any more. -/
theorem VerifiedScreeningHits.chance_ge (V : VerifiedScreeningHits) {m : ℕ} (h : V.n ≤ m) :
    V.q ≤ Screening.hit V.p m :=
  V.ok.2.2.trans (Screening.hit_mono V.ok.1 V.ok.2.1 h)

end Englib.Cert
