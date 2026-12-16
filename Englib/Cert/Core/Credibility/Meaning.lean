/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Credibility
public import Englib.Core.Credibility

/-!
# Simulation maturity certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedPcmm.meets`.
* `Cert.VerifiedNasaCredibility.meets`.
-/

@[expose] public section

open Englib.Credibility
open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **Every element meets its requirement.** -/
theorem VerifiedPcmm.meets (V : VerifiedPcmm) : ∀ p ∈ V.a.zip V.r, p.2 ≤ p.1 :=
  fun p hp => (colour_green_iff p.1 p.2).1 (V.ok.2.2.2.2 p hp)

end Englib.Cert

namespace Englib.Cert


/-- **Every factor reaches its threshold.** -/
theorem VerifiedNasaCredibility.meets (V : VerifiedNasaCredibility) :
    ∀ p ∈ V.a.zip V.t, p.2 ≤ p.1 :=
  fun p hp => (nasaGap_eq_zero_iff p.1 p.2).1 (V.ok.2.2.2.2 p hp)

end Englib.Cert
