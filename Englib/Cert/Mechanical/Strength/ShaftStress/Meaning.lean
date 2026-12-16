/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Mechanical.Strength.ShaftStress
public import Englib.Mechanical.Strength.ShaftStress

/-!
# Shaft strength certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedShaftStrength.mises_le`.
-/

@[expose] public section

open Englib.Cert

namespace Englib.Cert

/-- **At every point of every section, the von Mises stress is at most the allowed stress**:
`σ² + 3 τ² ≤ σₐ²` for every distance from the axis up to `d / 2` and every angle. -/
theorem VerifiedShaftStrength.mises_le (V : VerifiedShaftStrength) {s : ShaftData}
    (hs : s ∈ V.sections) {r θ : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ s.1 / 2) :
    (ShaftStress.ofRat s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2).misesSqAt r θ ≤
      (V.allowed : ℝ) ^ 2 :=
  ShaftStress.mises_le ((ShaftStress.checkQ_iff _ _ _ _ _ _ _).mp (V.ok s hs)) ShaftStress.piLo_le
    hr0 hr

end Englib.Cert
