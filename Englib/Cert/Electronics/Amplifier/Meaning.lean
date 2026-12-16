/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Electronics.Amplifier
public import Englib.Electronics.Amplifier

/-!
# Amplifier certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedAmplifier.mem`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The gain is within its limits** for all parts within their tolerances. -/
theorem VerifiedAmplifier.mem (V : VerifiedAmplifier) {a r s v u : ℝ} (hA : (V.data.alone : ℝ) ≤ a)
    (hr : (V.data.rLow : ℝ) ≤ r) (hr' : r ≤ V.data.rHigh) (hs : (V.data.sLow : ℝ) ≤ s)
    (hs' : s ≤ V.data.sHigh) (hv : 0 < v) (hu : Amplifier.IsAmplifier a r s v u) :
    V.data.low * v ≤ u ∧ u ≤ V.data.high * v :=
  Amplifier.Design.mem V.ok hA hr hr' hs hs' hv hu

end Englib.Cert
