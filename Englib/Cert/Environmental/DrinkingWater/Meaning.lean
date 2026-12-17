/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Environmental.DrinkingWater
public import Englib.Environmental.DrinkingWater
public import Englib.Cert.Core.DesignCode.Meaning

/-!
# Drinking water certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedDrinkingWater.complies`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

open DrinkingWater

/-- **The sample complies** with every transcribed clause that applies to it. -/
theorem VerifiedDrinkingWater.complies (V : VerifiedDrinkingWater) :
    V.regulation.rule.Complies V.sample :=
  Regulation.complies V.ok

end Englib.Cert
