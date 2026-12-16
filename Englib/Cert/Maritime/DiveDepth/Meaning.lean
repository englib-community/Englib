/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Maritime.DiveDepth
public import Englib.Maritime.DiveDepth

/-!
# Diving depth certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedDiveDepth.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The hull carries at most its allowable pressure**, at this depth and any shallower. -/
theorem VerifiedDiveDepth.within (V : VerifiedDiveDepth) {d' : ℚ} (h : d' ≤ V.d) :
    DiveDepth.pressure V.rho V.g d' ≤ V.p :=
  (DiveDepth.pressure_mono V.ok.1 h).trans V.ok.2

end Englib.Cert
