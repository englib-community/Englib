/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.IndustrialBiotech.Fermenter
public import Englib.IndustrialBiotech.Fermenter

/-!
# Fermenter productivity certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedFermenter.productivity_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The productivity is at least the claim**, with this turnaround and any shorter one. -/
theorem VerifiedFermenter.productivity_ge (V : VerifiedFermenter) {s : ℚ} (hs : 0 < V.t + s)
    (h : s ≤ V.t0) : V.r ≤ Fermenter.productivity V.P V.t s :=
  V.ok.2.2.trans (Fermenter.productivity_anti V.ok.1 hs h)

end Englib.Cert
