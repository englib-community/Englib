/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.PID
public import Englib.Control.PID

/-!
# Controller certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedPID.stable`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The loop is stable**: every root has a negative real part. -/
theorem VerifiedPID.stable (V : VerifiedPID) {m d k : ℝ} (hm : (V.data.massLow : ℝ) ≤ m)
    (hm' : m ≤ V.data.massHigh) (hd : (V.data.damping : ℝ) ≤ d) (hk : (V.data.stiffness : ℝ) ≤ k)
    {s : ℂ} (hs : (m : ℂ) * s ^ 3 + ((d + V.data.kd : ℝ) : ℂ) * s ^ 2 +
      ((k + V.data.kp : ℝ) : ℂ) * s + ((V.data.ki : ℝ) : ℂ) = 0) : s.re < 0 :=
  PID.Loop.stable V.ok hm hm' hd hk hs

end Englib.Cert
