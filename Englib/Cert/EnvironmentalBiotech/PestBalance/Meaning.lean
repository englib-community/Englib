/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.EnvironmentalBiotech.PestBalance
public import Englib.EnvironmentalBiotech.PredatorPrey

/-!
# Biological control balance certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedPestBalance.balance`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **At the balance point neither population changes, and the pest is at most at the level
claimed**, with this conversion and any better one. -/
theorem VerifiedPestBalance.balance (V : VerifiedPestBalance) {c' : ℚ} (h : V.cv ≤ c') :
    PredatorPrey.dx V.a V.b (PredatorPrey.pestStar V.b V.cv V.d)
        (PredatorPrey.enemyStar V.a V.b) = 0 ∧ PredatorPrey.pestStar V.b c' V.d ≤ V.P :=
  ⟨(PredatorPrey.balance V.a V.d V.ok.2.2.1.ne' V.ok.2.2.2.1.ne').1,
    (PredatorPrey.pestStar_anti V.ok.2.1 V.ok.2.2.1 V.ok.2.2.2.1 h).trans V.ok.2.2.2.2⟩

end Englib.Cert
