/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Geomatic.Helmert
public import Englib.Geomatic.Helmert
public import Englib.Core.Elementary.Sqrt

/-!
# Helmert transformation certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedHelmert.distSq_scale`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **Distances are all multiplied by the same scale** `√(p² + q²)` (any two points). -/
theorem VerifiedHelmert.distSq_scale (V : VerifiedHelmert) (a b : ℚ × ℚ) :
    Helmert.distSq (Helmert.transform V.p V.q V.tx V.ty a)
      (Helmert.transform V.p V.q V.tx V.ty b) = (V.p ^ 2 + V.q ^ 2) * Helmert.distSq a b :=
  Helmert.distSq_transform _ _ _ _ _ _

end Englib.Cert
