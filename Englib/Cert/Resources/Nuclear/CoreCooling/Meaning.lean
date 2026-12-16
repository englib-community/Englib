/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Resources.Nuclear.CoreCooling
public import Englib.Resources.Nuclear.CoreCooling

/-!
# Core cooling certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCooling.compliesGiven`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

open Nuclear

/-- Compliance, except for the criteria that need evidence. -/
theorem VerifiedCooling.compliesGiven (V : VerifiedCooling) (p q : Prop) :
    V.regulation.rule.CompliesGiven V.regulation.evidence (V.result p q) :=
  CoolingResult.compliesGiven (V.ok p q)

end Englib.Cert
