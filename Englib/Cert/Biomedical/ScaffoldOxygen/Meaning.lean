/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Biomedical.ScaffoldOxygen
public import Englib.Biomedical.ScaffoldOxygen

/-!
# Scaffold certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedScaffold.oxygen_everywhere`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The oxygen level is not negative at any depth.** -/
theorem VerifiedScaffold.oxygen_everywhere (V : VerifiedScaffold) (x : ℚ) :
    0 ≤ ScaffoldOxygen.level V.C₀ V.Q V.D V.L x :=
  (ScaffoldOxygen.all_nonneg_iff V.ok.1 V.ok.2.1).2 V.ok.2.2 x

end Englib.Cert
