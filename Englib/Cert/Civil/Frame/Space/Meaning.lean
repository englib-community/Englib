/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Civil.Frame.Space
public import Englib.Civil.Frame.Space

/-!
# Space frame certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedSpaceFrame.force`.
* `Cert.VerifiedSpaceFrame.moment`.
* `Cert.VerifiedSpaceFrame.strength`.
-/

@[expose] public section

open Finset Englib.Run Englib.Cert

namespace Englib.Cert

namespace VerifiedSpaceFrame

/-- Loads and reactions balance in each direction `k`. -/
theorem force (V : VerifiedSpaceFrame) (k : Fin 3) :
    ∑ i, (V.load i (Fin.castAdd 3 k) + V.reaction i (Fin.castAdd 3 k)) = 0 := by
  rw [← ((V.frame.EquilibriumQ_iff _).1 V.equilibrium).force k]
  exact sum_congr rfl fun i _ => (V.applied i k).1.symm

/-- Moments of loads and reactions balance about the origin, in each direction `k`. -/
theorem moment (V : VerifiedSpaceFrame) (k : Fin 3) :
    ∑ i, (V.state.pm i k + Vec3.cross (V.frame.pos i) (V.state.p i) k) = 0 :=
  ((V.frame.EquilibriumQ_iff _).1 V.equilibrium).moment k

/-- **Strength everywhere in every member.** -/
theorem strength (V : VerifiedSpaceFrame) (j : Fin V.m) {t : ℚ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    |V.frame.axial V.state j| / V.capacity.axial j +
        |V.frame.moment2 V.state j t| / V.capacity.bending2 j +
        |V.frame.moment3 V.state j t| / V.capacity.bending3 j ≤ 1 ∧
      |V.frame.shear2 V.state j| ≤ V.capacity.shear2 j ∧
      |V.frame.shear3 V.state j| ≤ V.capacity.shear3 j ∧
      |V.frame.torque V.state j t| ≤ V.capacity.torsion j :=
  V.frame.strength ((V.frame.EquilibriumQ_iff _).1 V.equilibrium)
    (V.frame.StrengthOKQ_eq _ _ ▸ V.strong) j h0 h1

end VerifiedSpaceFrame

end Englib.Cert
