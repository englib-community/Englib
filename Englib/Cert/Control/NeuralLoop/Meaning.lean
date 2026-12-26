/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.NeuralLoop
public import Englib.Control.NeuralLoop

/-!
# NeuralLoop: what a verified one means

The theorems about verified `neural-loop` certificates, apart from the checker so that the checker
runs without Mathlib.

## Main statements

* `Cert.VerifiedNeuralLoop.stays`, `Cert.VerifiedNeuralLoop.limits_hold`.
-/

@[expose] public section

open Englib.Control Englib.NeuralNet Finset

namespace Englib.Cert

variable (V : VerifiedNeuralLoop) {x : ℕ → Array ℝ}

/-- **From any state of the first region, the state is in the region of each time `t`, for ever**
(the regions in turn, then the last one): for any motion of the loop, whatever the disturbance, the
error of the command and the error of the measure at each step, within their bounds. -/
theorem VerifiedNeuralLoop.stays (h0 : NeuralLoop.In V.L (NeuralLoop.region V.Ss 0) (x 0))
    (hx : ∀ t, NeuralLoop.Next V.L (x t) (x (t + 1))) (t : ℕ) :
    NeuralLoop.In V.L (NeuralLoop.region V.Ss t) (x t) :=
  NeuralLoop.stays V.ok h0 hx t

/-- **Every limit `weights · x ≤ bound` holds at every time.** -/
theorem VerifiedNeuralLoop.limits_hold
    (h0 : NeuralLoop.In V.L (NeuralLoop.region V.Ss 0) (x 0))
    (hx : ∀ t, NeuralLoop.Next V.L (x t) (x (t + 1))) (t : ℕ) :
    ∀ l ∈ V.limits, ∑ i ∈ range V.L.n, ((at0 l.1 i : ℚ) : ℝ) * at0 (x t) i ≤ l.2 :=
  NeuralLoop.limits V.ok h0 hx t

end Englib.Cert
