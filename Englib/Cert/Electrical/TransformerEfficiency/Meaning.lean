/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Electrical.TransformerEfficiency
public import Englib.Core.Elementary.Sqrt
public import Englib.Electrical.Machines.Transformer

/-!
# Transformer efficiency certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedTransformerEfficiency.efficiency_ge`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The efficiency is at least the claim**, and so is the efficiency at the best load `b`
(where `c b² = i`). -/
theorem VerifiedTransformerEfficiency.efficiency_ge (V : VerifiedTransformerEfficiency) {b : ℚ}
    (hb : 0 < b) (he : V.cu * b ^ 2 = V.i) :
    V.eta ≤ Transformer.efficiency V.S V.i V.cu V.x ∧
      V.eta ≤ Transformer.efficiency V.S V.i V.cu b := by
  obtain ⟨hS, hi, hc, hx, h⟩ := V.ok
  exact ⟨h, h.trans (Transformer.efficiency_le hS hi hc hx hb he)⟩

end Englib.Cert
