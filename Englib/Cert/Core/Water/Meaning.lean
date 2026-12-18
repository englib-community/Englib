/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Water
public import Englib.Core.Water
public import Englib.Core.Elementary.RatAbs

/-!
# Water and steam certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedWater.liquid_mem`.
* `Cert.VerifiedWater.steam_mem`.
* `Cert.VerifiedWater.enthalpy_close`.
* `Cert.VerifiedWater.volume_close`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **A liquid point is in region 1.** -/
theorem VerifiedWater.liquid_mem (V : VerifiedWater) (h : V.liquid = true) :
    IF97.Liquid V.p V.T :=
  (V.region.1 h).valid

/-- **A steam point is in region 2.** -/
theorem VerifiedWater.steam_mem (V : VerifiedWater) (h : V.liquid = false) :
    IF97.Steam V.p V.T :=
  (V.region.2 h).valid

/-- **The enthalpy agrees with IAPWS-IF97** within the relative tolerance. -/
theorem VerifiedWater.enthalpy_close (V : VerifiedWater) :
    |V.h - waterEnthalpy V.liquid V.p V.T| ≤ V.tol * |waterEnthalpy V.liquid V.p V.T| := by
  simpa only [Rat.abs_eq_abs] using V.close.1

/-- **The volume agrees with IAPWS-IF97** within the relative tolerance. -/
theorem VerifiedWater.volume_close (V : VerifiedWater) :
    |V.v - waterVolume V.liquid V.p V.T| ≤ V.tol * |waterVolume V.liquid V.p V.T| := by
  simpa only [Rat.abs_eq_abs] using V.close.2

end Englib.Cert
