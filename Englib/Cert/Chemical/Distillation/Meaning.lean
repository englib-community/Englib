/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Chemical.Distillation
public import Englib.Chemical.Distillation

/-!
# Column certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedColumn.enough`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The column has enough stages.** -/
theorem VerifiedColumn.enough (V : VerifiedColumn) {x y : ℕ → ℚ}
    (hc : Distillation.IsColumn V.data.data x y) :
    x (V.data.stages - 1) ≤ V.data.data.bottom ∧ ∀ k < V.data.stages - 1, x (k + 1) < x k :=
    Distillation.Column.ok (Distillation.Column.CheckQ_eq V.data ▸ V.ok) hc

end Englib.Cert
