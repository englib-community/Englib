/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Nanotechnology.Bragg
public import Englib.Nanotechnology.Bragg

/-!
# Bragg mirror certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedBragg.quarter_wave`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **Every layer has optical thickness `w / 4`.** -/
theorem VerifiedBragg.quarter_wave (V : VerifiedBragg) (i : Fin V.k) : V.n i * V.t i = V.w / 4 := by
  rw [(V.ok.2 i).2]
  exact Bragg.optical V.w (V.ok.2 i).1.ne'

end Englib.Cert
