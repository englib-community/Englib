/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Environmental.Landfill
public import Englib.Environmental.Landfill

/-!
# Landfill life certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedLandfill.life_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The landfill lasts at least the years claimed**, with any share recycled from `r` up to
below 1. -/
theorem VerifiedLandfill.life_ge (C : VerifiedLandfill) {r' : ℚ} (h : C.r ≤ r') (h1 : r' < 1) :
    C.N ≤ Landfill.life C.V C.ρ C.W r' :=
  C.ok.2.2.2.trans (Landfill.life_mono C.ok.1 C.ok.2.1 h h1)

end Englib.Cert
