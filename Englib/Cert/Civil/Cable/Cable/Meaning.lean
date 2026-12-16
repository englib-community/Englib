/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Civil.Cable.Cable
public import Englib.Civil.Cable.Cable

/-!
# Cable certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedCable.ok'`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- **The cable carries the load and does not sag too much.** -/
theorem VerifiedCable.ok' (V : VerifiedCable) {y s : ℝ → ℝ}
    (hc : Cable.IsCable V.data.pull V.data.load V.data.span y s) :
    (∀ x : ℝ, 0 ≤ x → x ≤ V.data.span →
      (V.data.pull : ℝ) ^ 2 * (1 + s x ^ 2) ≤ (V.data.strength : ℝ) ^ 2) ∧
      -y (V.data.span / 2) ≤ V.data.sag := Cable.Design.ok V.ok hc

end Englib.Cert
