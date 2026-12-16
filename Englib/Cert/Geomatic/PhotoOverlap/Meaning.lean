/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Geomatic.PhotoOverlap
public import Englib.Geomatic.Overlap

/-!
# Aerial photo overlap certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedPhotoOverlap.covers`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The photographs overlap at least as claimed**, and so when flown higher. -/
theorem VerifiedPhotoOverlap.covers (V : VerifiedPhotoOverlap) {H' : ℚ} (h : V.H ≤ H') :
    V.p ≤ Overlap.overlap V.B V.s H' V.f := by
  obtain ⟨hb, hs, hH, hp⟩ := V.ok
  exact hp.trans (Overlap.overlap_mono hb hs hH h)

end Englib.Cert
