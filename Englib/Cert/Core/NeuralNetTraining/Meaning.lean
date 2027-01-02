/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.NeuralNetTraining
public import Englib.Core.NeuralNet.Training

/-!
# Training steps: what a verified certificate means

## Main statements

* `Cert.VerifiedTrainingStep.derivative`, `Cert.VerifiedTrainingStep.weights_near`.
-/

@[expose] public section

open Englib.Training

namespace Englib.Cert

/-- The mean loss of the batch. -/
noncomputable def meanLoss (net : Net ℝ) (batch : List (List ℚ × List ℚ)) : ℝ :=
  total (batch.map fun e => loss net (castList e.1) (castList e.2)) / batch.length

/-- **Every new weight is within `tolerance` of the step** of gradient descent with the momentum and
weight decay given. -/
theorem VerifiedTrainingStep.weights_near (W : VerifiedTrainingStep) :
    Near W.tol W.stored (weightsNext W.rate W.net (velocityNext W.momentum W.decay
      W.batch.length W.velocity (gradSum W.net W.batch) W.net)) :=
  nearNet_spec W.near

/-- **The gradient used is the derivative of the mean loss**: along every direction `D`, if no
hidden neuron computes exactly 0, the derivative is the sum over the examples of the products of
backpropagation's numbers with `D`, divided by the number of examples. -/
theorem VerifiedTrainingStep.derivative (W : VerifiedTrainingStep) (D : Net ℝ)
    (hD : List.Forall₂ SameLayer (castNet W.net) D)
    (hz : ∀ e ∈ W.batch, Smooth (castNet W.net) (castList e.1)) :
    HasDerivAt (fun ε => meanLoss (move ε (castNet W.net) D) W.batch)
      (total (W.batch.map fun e => pairing (castNet (grad W.net e.1 e.2).1) D) / W.batch.length)
      0 := by
  have shapes : ∀ (n : ℕ) (net : Net ℚ), shaped n net = true → shaped n (castNet net) = true := by
    intro n net
    induction net generalizing n with
    | nil => simp [castNet, mapNet, shaped]
    | cons L net ih =>
      intro h
      rw [shaped, Bool.and_eq_true] at h
      have rest := ih _ h.2
      simp only [castNet, mapNet, List.map_cons, shaped, Bool.and_eq_true] at rest ⊢
      refine ⟨?_, by simpa [mapLayer] using rest⟩
      have := h.1
      simp only [List.all_eq_true, beq_iff_eq] at this ⊢
      intro r hr
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      simpa [castList] using this s hs
  have batch := hasDerivAt_batch (castNet W.net) D
    (W.batch.map fun e => (castList e.1, castList e.2)) (by simpa [castNet, mapNet] using
      W.nonempty) hD
    (fun e he => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
      refine ⟨?_, hz f hf⟩
      have := shapes _ _ (List.all_eq_true.mp W.shape f hf)
      simpa [castList] using this)
  simp only [List.map_map, Function.comp_def] at batch
  unfold meanLoss
  refine (batch.div_const _).congr_deriv ?_
  congr 2
  exact List.map_congr_left fun e _ => by rw [cast_grad W.net e.1 e.2]

end Englib.Cert
