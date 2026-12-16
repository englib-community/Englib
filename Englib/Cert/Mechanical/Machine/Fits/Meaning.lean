/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Mechanical.Machine.Fits
public import Englib.Mechanical.Machine.Fits

/-!
# Fit certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedFit.within`.
-/

@[expose] public section

open Englib.Cert

namespace Englib.Cert

/-- **Any hole and shaft made within their limits have a clearance (µm) between `lo` and
`hi`.** -/
theorem VerifiedFit.within (V : VerifiedFit) {hole shaft : ℚ}
    (hh : V.d + V.fit.holeLo / 1000 ≤ hole ∧ hole ≤ V.d + V.fit.holeHi / 1000)
    (hs : V.d + V.fit.shaftLo / 1000 ≤ shaft ∧ shaft ≤ V.d + V.fit.shaftHi / 1000) :
    V.lo ≤ (hole - shaft) * 1000 ∧ (hole - shaft) * 1000 ≤ V.hi := by
  have := V.fit.clearance_between hh hs
  exact ⟨le_trans V.loOk this.1, le_trans this.2 V.hiOk⟩

end Englib.Cert
