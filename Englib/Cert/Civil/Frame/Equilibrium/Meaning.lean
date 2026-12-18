/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Civil.Frame.Equilibrium
public import Englib.Civil.Frame.Equilibrium

/-!
# Plane frame certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedFrame.force_x`.
* `Cert.VerifiedFrame.force_y`.
* `Cert.VerifiedFrame.strength`.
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

end VerifiedFrame

end Englib.Cert
