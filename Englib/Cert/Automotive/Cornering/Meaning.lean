/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Automotive.Cornering
public import Englib.Automotive.Cornering

/-!
# Cornering certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCornering.grips`.
* `Cert.VerifiedCornering.upright`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The tyres hold** at every speed `w` with `|w| ≤ |v|`, in every curve of radius at least
`r`. -/
theorem VerifiedCornering.grips (V : VerifiedCornering) {w r' : ℚ} (hw : w ^ 2 ≤ V.v ^ 2)
    (hr : V.r ≤ r') : Cornering.Grips V.μ V.g r' w := by
  obtain ⟨hμ, hg, -, -, hG, -⟩ := V.ok
  exact (show Cornering.Grips V.μ V.g V.r w from hw.trans hG).wider (mul_nonneg hμ hg) hr

end Englib.Cert

namespace Englib.Cert

/-- **The car does not tip** at every speed `w` with `|w| ≤ |v|`. -/
theorem VerifiedCornering.upright (V : VerifiedCornering) {w : ℚ} (hw : w ^ 2 ≤ V.v ^ 2) :
    Cornering.Upright V.g V.r V.b V.h w := by
  obtain ⟨-, -, -, hh, -, hU⟩ := V.ok
  exact (mul_le_mul_of_nonneg_right hw hh).trans hU

end Englib.Cert
