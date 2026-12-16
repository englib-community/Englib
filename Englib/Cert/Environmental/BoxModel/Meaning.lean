/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Environmental.BoxModel
public import Englib.Environmental.BoxModel

/-!
# Urban air box model certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedBoxModel.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The air stays at most at the concentration claimed**, and so with a deeper mixed layer. -/
theorem VerifiedBoxModel.within (V : VerifiedBoxModel) {H' : ℚ} (h : V.H ≤ H') :
    BoxModel.concentration V.Cb V.q V.L V.u H' ≤ V.C := by
  obtain ⟨hq, hu, hH, hC⟩ := V.ok
  exact (BoxModel.concentration_anti hq hu hH h).trans hC

end Englib.Cert
