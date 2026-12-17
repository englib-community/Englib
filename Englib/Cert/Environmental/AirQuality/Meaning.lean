/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Environmental.AirQuality
public import Englib.Environmental.AirQuality
public import Englib.Cert.Core.DesignCode.Meaning

/-!
# Ambient air quality certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedAirQuality.complies`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

open AirQuality

/-- **The averages comply** with every transcribed limit value on that pollutant and period. -/
theorem VerifiedAirQuality.complies (V : VerifiedAirQuality) :
    V.regulation.rule.Complies V.series :=
  Regulation.complies V.ok

end Englib.Cert
