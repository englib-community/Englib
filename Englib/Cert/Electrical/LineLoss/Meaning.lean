/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Electrical.LineLoss
public import Englib.Electrical.Power.Line

/-!
# Line loss certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedLineLoss.loss_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The line loses at most the power claimed**, for any current giving this power, and so at any
higher voltage. -/
theorem VerifiedLineLoss.loss_le (V : VerifiedLineLoss) {a b W : ℚ} (hP : V.P = V.Vr * a)
    (hQ : V.Qr = -(V.Vr * b)) (hW : V.Vr ≤ W) :
    V.R * (a ^ 2 + b ^ 2) ≤ V.L ∧ V.R * (V.P ^ 2 + V.Qr ^ 2) / W ^ 2 ≤ V.L := by
  obtain ⟨hV, hR, hL⟩ := V.ok
  exact ⟨(PowerLine.IsFlow.loss_eq hV.ne' hP hQ) ▸ hL,
    (PowerLine.loss_anti hR hV hW).trans hL⟩

end Englib.Cert
