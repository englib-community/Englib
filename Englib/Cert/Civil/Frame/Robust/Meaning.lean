/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Civil.Frame.Robust
public import Englib.Cert.Civil.Frame.Equilibrium.Meaning
public import Englib.Civil.Frame.Ductile

/-!
# Robust plane frames: what a verified certificate means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.RemovalScenario.static`.
* `Cert.VerifiedFrameDuctile.shear_le`.
* `Cert.VerifiedFrameDuctile.joint_columns`.
-/

@[expose] public section

open Finset Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The frame without the removed members does not collapse** under the scenario's loads:
for every motion the supports allow, the loads do at most the work the remaining members can
dissipate (rigid, perfectly plastic members, linear interaction). -/
theorem RemovalScenario.static (S : RemovalScenario) (v : Frame.Motion S.frame.n)
    (hv : S.frame.Fixed v) :
    ∑ i, ((S.frame.load i 0 : ℝ) * v.u i + (S.frame.load i 1 : ℝ) * v.w i +
      (S.frame.load i 2 : ℝ) * v.θ i) ≤
      ∑ j, if S.removed j then 0 else S.frame.frame.dissipation v S.frame.capacity j := by
  have h := S.frame.frame.static_without v ((S.frame.frame.EquilibriumQ_iff _).1
    S.frame.equilibrium) (Frame.StrengthOKQ_eq S.frame.frame _ _ ▸ S.frame.strong) S.removed
    S.zero
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) h
  obtain ⟨a0, a1, a2⟩ := S.frame.applied i
  obtain ⟨f0, f1, f2⟩ := hv i
  have r (k : Fin 3) (x : ℝ) (hx : S.frame.restrained i k = true → x = 0) :
      (S.frame.reaction i k : ℝ) * x = 0 := by
    cases hk : S.frame.restrained i k
    · simp [S.frame.admissible i k hk]
    · simp [hx hk]
  rw [a0, a1, a2]
  push_cast
  linear_combination -(r 0 _ f0) - r 1 _ f1 - r 2 _ f2

namespace VerifiedFrameDuctile

variable (V : VerifiedFrameDuctile)

/-- **Shear never reaches its strength before bending**: in every state of the frame in
equilibrium whose end moments are within `γ` times the bending strengths, every shear force
is within its shear strength. -/
theorem shear_le {s : Frame.State V.n V.m} (h : V.frame.Equilibrium s) (j : Fin V.m)
    (hs : |s.ms j| ≤ V.γ * V.capacity.bending j) (he : |s.me j| ≤ V.γ * V.capacity.bending j) :
    |V.frame.shear s j| ≤ V.capacity.shear j :=
  V.frame.shear_le h (V.shear j) hs he

/-- **Strong columns, weak beams**: at every listed joint, in every state in equilibrium whose
beam moments there are within `γ` times their bending strengths, the columns there use at most
`γ / ρ` of their joint bending strength (net of an applied moment). -/
theorem joint_columns {s : Frame.State V.n V.m} (h : V.frame.Equilibrium s) {J}
    (hJ : J ∈ V.joints) (hbeam : ∀ j ∈ J.2.2.1,
      |V.frame.endMoment s J.1 j| ≤ V.γ * V.capacity.bending j) :
    J.2.2.2 * (|(J.2.1.map (V.frame.endMoment s J.1)).sum| - |s.pm J.1|) ≤
      V.γ * (J.2.1.map V.capacity.bending).sum :=
  V.frame.joint_columns h (V.joint J hJ) V.nonneg hbeam

end VerifiedFrameDuctile

end Englib.Cert
