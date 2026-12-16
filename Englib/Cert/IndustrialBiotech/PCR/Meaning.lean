/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.IndustrialBiotech.PCR
public import Englib.IndustrialBiotech.PCR

/-!
# PCR certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedPcr.reaches`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The target is reached, also with more cycles or a higher efficiency.** -/
theorem VerifiedPcr.reaches (V : VerifiedPcr) {e' : ℚ} {m : ℕ} (he : V.e ≤ e') (hm : V.n ≤ m) :
    V.target ≤ PCR.copies V.N₀ e' m :=
  V.ok.2.2.trans ((PCR.copies_mono V.ok.1 V.ok.2.1 hm).trans
    (PCR.copies_eff V.ok.1 V.ok.2.1 he m))

end Englib.Cert
