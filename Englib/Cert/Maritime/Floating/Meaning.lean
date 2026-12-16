/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Maritime.Floating
public import Englib.Maritime.Floating

/-!
# Floating certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedFloating.arm_pos`.
* `Cert.VerifiedFloating.dry_wet`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The barge comes back**: the lever is positive. -/
theorem VerifiedFloating.arm_pos (V : VerifiedFloating) {t c yb zb : ℝ} (ht : 0 < t) (hc : 0 < c)
    (hy : yb = (V.barge.breadth : ℝ) ^ 2 / (12 * V.barge.draft) * t)
    (hz : zb = (V.barge.draft : ℝ) / 2 +
      (V.barge.breadth : ℝ) ^ 2 / (12 * V.barge.draft) * t ^ 2 / 2) :
    0 < c * yb + c * t * (zb - V.barge.centre) := Floating.Barge.arm_pos V.ok ht hc hy hz

end Englib.Cert

namespace Englib.Cert

/-- **The deck stays dry and the bottom wet.** -/
theorem VerifiedFloating.dry_wet (V : VerifiedFloating) {t y : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ V.barge.tilt) (hy : |y| ≤ V.barge.breadth / 2) :
    0 ≤ V.barge.draft + t * y ∧ V.barge.draft + t * y ≤ V.barge.deck :=
  Floating.Barge.dry_wet V.ok ht0 ht hy

end Englib.Cert
