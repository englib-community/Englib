/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Resources.Washing
public import Englib.Resources.Washing

/-!
# Washing stage certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedWashStages.within`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **At most the share claimed is left**, and so with more water per wash. -/
theorem VerifiedWashStages.within (V : VerifiedWashStages) {r' : ℚ} (h : V.r ≤ r') :
    Washing.left r' V.n ≤ V.f :=
  (Washing.left_anti V.ok.1 h V.n).trans V.ok.2

end Englib.Cert
