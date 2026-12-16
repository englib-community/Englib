/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Communications.Eirp
public import Englib.Communications.Antenna

/-!
# EIRP limit certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedEirp.eirp_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The EIRP is at most the limit**, at this power and any lower one. -/
theorem VerifiedEirp.eirp_le (V : VerifiedEirp) {P' : ℚ} (h : P' ≤ V.P) :
    Antenna.eirp P' V.G V.L ≤ V.lim :=
  Antenna.eirp_le_iff.2 ((Antenna.eirp_le_iff.1 V.ok).trans' h)

end Englib.Cert
