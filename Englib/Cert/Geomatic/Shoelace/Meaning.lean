/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Geomatic.Shoelace
public import Englib.Core.Elementary.RatAbs
public import Englib.Geomatic.Shoelace

/-!
# Parcel area certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedParcel.area_eq`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The area is exactly half the shoelace sum**, wherever the origin of the grid is. -/
theorem VerifiedParcel.area_eq (V : VerifiedParcel) (a b : ℚ) :
    |Shoelace.twiceArea (fun i => V.x i + a) (fun i => V.y i + b)| / 2 = V.A := by
  rw [Shoelace.twiceArea_translate]
  simpa only [Shoelace.twiceAreaQ_eq, Rat.abs_eq_abs] using V.ok.2

end Englib.Cert
