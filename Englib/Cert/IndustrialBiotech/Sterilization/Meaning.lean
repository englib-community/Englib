/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.IndustrialBiotech.Sterilization
public import Englib.IndustrialBiotech.Sterilization

/-!
# Sterilization certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedSterilization.more`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The target holds, also with more reductions.** -/
theorem VerifiedSterilization.more (V : VerifiedSterilization) {m : ℕ} (hm : V.n ≤ m) :
    Sterilization.survivors V.N₀ m ≤ V.T :=
  (Sterilization.anti V.ok.1 hm).trans V.ok.2

end Englib.Cert
