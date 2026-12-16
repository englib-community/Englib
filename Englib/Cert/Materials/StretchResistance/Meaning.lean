/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Materials.StretchResistance
public import Englib.Materials.Stretchable

/-!
# Stretchable conductor certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedStretchResistance.resistance_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The resistance stays at most the limit** for every stretch up to the one given. -/
theorem VerifiedStretchResistance.resistance_le (V : VerifiedStretchResistance) {t : ℚ} (h0 : 0 ≤ t)
    (h : t ≤ V.s) : Stretchable.resistance V.R0 t ≤ V.Rmax :=
  (Stretchable.resistance_mono V.ok.1 h0 h).trans V.ok.2.2

end Englib.Cert
