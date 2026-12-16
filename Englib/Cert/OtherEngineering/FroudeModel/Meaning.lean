/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.OtherEngineering.FroudeModel
public import Englib.OtherEngineering.Similitude

/-!
# Froude scale model certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedFroudeModel.same_froude`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The model has the Froude number of the full-size flow**, at every length and gravity, and
times scale by the length scale (squared times). -/
theorem VerifiedFroudeModel.same_froude (V : VerifiedFroudeModel) (g L : ℚ) :
    Similitude.froudeSq (V.vm ^ 2) g (V.s * L) = Similitude.froudeSq (V.vp ^ 2) g L := by
  rw [V.ok.2]
  exact Similitude.froude_same V.ok.1.ne'

end Englib.Cert
