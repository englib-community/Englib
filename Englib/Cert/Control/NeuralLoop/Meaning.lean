/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.NeuralLoop
public import Englib.Control.NeuralLoop.Flow

/-!
# NeuralLoop: what a verified one means

The theorems about verified `neural-loop` certificates, apart from the checker so that the checker
runs without Mathlib.

## Main statements

* `Cert.VerifiedNeuralLoop.stays`, `Cert.VerifiedNeuralLoop.limits_hold`: a linear plant.
* `Cert.VerifiedPlantLoop.stays`, `Cert.VerifiedPlantLoop.limits_hold`: a plant given by operations.
* `Cert.VerifiedFlowLoop.stays`, `Cert.VerifiedFlowLoop.limits_hold`: a differential equation, at
  every real time.
-/

@[expose] public section

open Englib.Control Englib.NeuralNet Finset

namespace Englib.Cert

section linear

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

end linear

section plant

variable (V : VerifiedPlantLoop) {x : ℕ → Array ℝ}

/-- **From any state of the first region, the state is in the region of each step `t`, for ever**,
for a plant given by its operations: for any motion of the loop, whatever the disturbance, the error
of the command and the error of the measure at each step, within their bounds. -/
theorem VerifiedPlantLoop.stays
    (h0 : NeuralLoop.In V.L.toFrame (NeuralLoop.region V.Ss 0) (x 0))
    (hx : ∀ t, V.L.Next (x t) (x (t + 1))) (t : ℕ) :
    NeuralLoop.In V.L.toFrame (NeuralLoop.region V.Ss t) (x t) :=
  NeuralLoop.Plant.stays V.ok h0 hx t

/-- **Every limit `weights · x ≤ bound` holds at every step.** -/
theorem VerifiedPlantLoop.limits_hold
    (h0 : NeuralLoop.In V.L.toFrame (NeuralLoop.region V.Ss 0) (x 0))
    (hx : ∀ t, V.L.Next (x t) (x (t + 1))) (t : ℕ) :
    ∀ l ∈ V.limits, ∑ i ∈ range V.L.n, ((at0 l.1 i : ℚ) : ℝ) * at0 (x t) i ≤ l.2 :=
  NeuralLoop.Plant.limits V.ok h0 hx t

end plant

section flow

variable (V : VerifiedFlowLoop) {x : ℝ → Array ℝ} {H : ℝ}

/-- **From any state of the first region, the state is in the proved regions at every real time**,
for a plant that is a differential equation. `x` is any solution until any time `H`, with the
command of each sample held for one period, whatever the disturbance at each instant and the errors
at each sample, within their bounds. At the sample `k` it is in the region `start` of the period,
and until the next sample in its region `during`. -/
theorem VerifiedFlowLoop.stays
    (h0 : NeuralLoop.In V.L.toFrame (NeuralLoop.region V.Ss 0).start (x 0))
    (hx : V.L.Motion x H) (k : ℕ) (hk : k * (V.L.period : ℝ) ≤ H) :
    NeuralLoop.In V.L.toFrame (NeuralLoop.region V.Ss k).start (x (k * (V.L.period : ℝ))) ∧
      ∀ t, k * (V.L.period : ℝ) ≤ t → t ≤ (k + 1) * (V.L.period : ℝ) → t ≤ H →
        NeuralLoop.In V.L.toFrame (NeuralLoop.region V.Ss k).during (x t) :=
  NeuralLoop.Flow.stays V.ok h0 hx k hk

/-- **Every limit `weights · x ≤ bound` holds at every real time** of the motion. -/
theorem VerifiedFlowLoop.limits_hold
    (h0 : NeuralLoop.In V.L.toFrame (NeuralLoop.region V.Ss 0).start (x 0))
    (hx : V.L.Motion x H) {t : ℝ} (ht0 : 0 ≤ t) (htH : t ≤ H) :
    ∀ l ∈ V.limits, ∑ i ∈ range V.L.n, ((at0 l.1 i : ℚ) : ℝ) * at0 (x t) i ≤ l.2 :=
  NeuralLoop.Flow.limits V.ok h0 hx ht0 htH

end flow

end Englib.Cert
