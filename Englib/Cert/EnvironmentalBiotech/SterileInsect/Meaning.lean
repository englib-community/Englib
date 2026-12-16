/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.EnvironmentalBiotech.SterileInsect
public import Englib.EnvironmentalBiotech.SterileInsect

/-!
# Sterile insect release certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedSterileRelease.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **At most the share of fertile matings claimed**, and so with any larger release. -/
theorem VerifiedSterileRelease.within (V : VerifiedSterileRelease) {S' : ℚ} (h : V.S ≤ S') :
    SterileInsect.fertile V.W S' ≤ V.f :=
  (SterileInsect.fertile_anti V.ok.1 V.ok.2.1 h).trans V.ok.2.2

end Englib.Cert
