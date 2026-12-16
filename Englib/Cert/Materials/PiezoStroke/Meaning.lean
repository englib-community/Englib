/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Materials.PiezoStroke
public import Englib.Materials.Piezo

/-!
# Piezoelectric stack certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedPiezoStroke.stroke_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The stack moves at least the stroke claimed**, and so does any stack with more layers. -/
theorem VerifiedPiezoStroke.stroke_ge (V : VerifiedPiezoStroke) {m : ℕ} (h : V.n ≤ m) :
    V.x ≤ Piezo.stroke m V.d V.Vv := by
  refine V.ok.2.trans ?_
  unfold Piezo.stroke
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) V.ok.1

end Englib.Cert
