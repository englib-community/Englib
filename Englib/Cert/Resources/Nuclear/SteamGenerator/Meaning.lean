/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Resources.Nuclear.SteamGenerator
public import Englib.Resources.Nuclear.SteamGenerator

/-!
# Steam generator certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedSteamGenerator.le_heat`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

open Nuclear

/-- Enough heat. -/
theorem VerifiedSteamGenerator.le_heat (V : VerifiedSteamGenerator) :
    (V.needed : ℝ) ≤ V.generator.heat :=
  SteamGenerator.le_heat_of_check V.ok

end Englib.Cert
