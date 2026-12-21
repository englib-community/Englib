/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Civil.Frame.Equilibrium
public import Englib.Civil.Frame.Plastic

/-!
# Plane frame certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedFrame.force_x`.
* `Cert.VerifiedFrame.force_y`.
* `Cert.VerifiedFrame.strength`.
* `Cert.VerifiedFrame.static`.
-/

@[expose] public section

open Finset Englib.Run Englib.Cert

namespace Englib.Cert

namespace VerifiedFrame

/-- Horizontal loads and reactions balance. -/
theorem force_x (V : VerifiedFrame) : ∑ i, (V.load i 0 + V.reaction i 0) = 0 := by
  rw [← ((V.frame.EquilibriumQ_iff _).1 V.equilibrium).force_x]
  exact sum_congr rfl fun i _ => (V.applied i).1.symm

/-- Vertical loads and reactions balance. -/
theorem force_y (V : VerifiedFrame) : ∑ i, (V.load i 1 + V.reaction i 1) = 0 := by
  rw [← ((V.frame.EquilibriumQ_iff _).1 V.equilibrium).force_y]
  exact sum_congr rfl fun i _ => (V.applied i).2.1.symm

/-- **Strength everywhere in every member.** -/
theorem strength (V : VerifiedFrame) (j : Fin V.m) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    |V.frame.axial V.state j| / V.capacity.axial j +
      |V.frame.innerMoment V.state j t| / V.capacity.bending j ≤ 1 ∧
    |V.frame.shear V.state j| ≤ V.capacity.shear j :=
  V.frame.strength ((V.frame.EquilibriumQ_iff _).1 V.equilibrium)
    (Frame.StrengthOKQ_eq V.frame _ _ ▸ V.strong) j h0 h1

/-- A motion that is zero where a support restrains the node: there the reactions do no work. -/
def Fixed (V : VerifiedFrame) (v : Frame.Motion V.n) : Prop :=
  ∀ i, (V.restrained i 0 = true → v.u i = 0) ∧ (V.restrained i 1 = true → v.w i = 0) ∧
    (V.restrained i 2 = true → v.θ i = 0)

/-- **Static theorem**: for every motion that the supports allow, the loads do at most the work
that the members can dissipate (`Frame.dissipation`, linear interaction with the strengths of
the certificate). So no mechanism of the rigid, perfectly plastic frame collapses under the
loads; `Frame.static_of_yield` gives the same for any convex section yield set through those
strengths. -/
theorem static (V : VerifiedFrame) (v : Frame.Motion V.n) (hv : V.Fixed v) :
    ∑ i, ((V.load i 0 : ℝ) * v.u i + (V.load i 1 : ℝ) * v.w i + (V.load i 2 : ℝ) * v.θ i) ≤
      ∑ j, V.frame.dissipation v V.capacity j := by
  have h := V.frame.static v ((V.frame.EquilibriumQ_iff _).1 V.equilibrium)
    (Frame.StrengthOKQ_eq V.frame _ _ ▸ V.strong)
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) h
  obtain ⟨a0, a1, a2⟩ := V.applied i
  obtain ⟨f0, f1, f2⟩ := hv i
  have r (k : Fin 3) (x : ℝ) (hx : V.restrained i k = true → x = 0) :
      (V.reaction i k : ℝ) * x = 0 := by
    cases hk : V.restrained i k
    · simp [V.admissible i k hk]
    · simp [hx hk]
  rw [a0, a1, a2]
  push_cast
  linear_combination -(r 0 _ f0) - r 1 _ f1 - r 2 _ f2

end VerifiedFrame

end Englib.Cert
