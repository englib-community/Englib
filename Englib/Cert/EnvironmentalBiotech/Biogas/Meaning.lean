/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.EnvironmentalBiotech.Biogas
public import Englib.EnvironmentalBiotech.Biogas

/-!
# Biogas certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedBiogas.enough`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The feed is at least `E / (B H)`.** -/
theorem VerifiedBiogas.enough (V : VerifiedBiogas) : V.E / (V.B * V.H) ≤ V.VS :=
  (Biogas.enough_iff V.ok.1).1 V.ok.2

end Englib.Cert
