/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Civil.Geotech.EarthPressure
public import Englib.Civil.Geotech.EarthPressure

/-!
# Retaining wall certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedRetainingWall.stable`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The wall neither slides nor tips over**, for any earth pressure coefficient up to `k`. -/
theorem VerifiedRetainingWall.stable (V : VerifiedRetainingWall) {k : ℚ} (hk0 : 0 ≤ k)
    (hk : k ≤ V.w.k) :
    k * V.w.soil * V.w.height ^ 2 / 2 ≤ V.w.friction * V.w.weight ∧
      k * V.w.soil * V.w.height ^ 2 / 2 * (V.w.height / 3) ≤ V.w.weight * V.w.arm :=
  ⟨Geotech.Wall.no_sliding V.ok hk0 hk, Geotech.Wall.no_overturning V.ok hk0 hk⟩

end Englib.Cert
