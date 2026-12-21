/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Civil.Frame.Collapse
public import Englib.Cert.Civil.Frame.Equilibrium.Meaning

/-!
# Plastic collapse of plane frames: what a verified certificate means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedFrameCollapse.carries`.
* `Cert.VerifiedFrameCollapse.le_upper`.
-/

@[expose] public section

open Finset Englib.Run Englib.Cert

namespace Englib.Cert

namespace VerifiedFrameCollapse

variable (V : VerifiedFrameCollapse)

/-- Work of the load pattern on a motion. -/
def patternWork (v : Frame.Motion V.frame.n) : ℝ :=
  ∑ i, ((V.pattern i 0 : ℝ) * v.u i + (V.pattern i 1 : ℝ) * v.w i + (V.pattern i 2 : ℝ) * v.θ i)

/-- **No mechanism collapses under `required × p`**: for every motion the supports allow,
`required` times the work of the pattern is at most what the members dissipate (rigid,
perfectly plastic members, linear interaction with the strengths of the certificate;
`Frame.static_of_yield` extends it to any convex section yield set through them). -/
theorem carries (v : Frame.Motion V.frame.n) (hv : V.frame.Fixed v) :
    (V.req : ℝ) * V.patternWork v ≤ ∑ j, V.frame.frame.dissipation v V.frame.capacity j := by
  have h := V.frame.static v hv
  have e : ∑ i, ((V.frame.load i 0 : ℝ) * v.u i + (V.frame.load i 1 : ℝ) * v.w i +
      (V.frame.load i 2 : ℝ) * v.θ i) = (V.μ : ℝ) * V.patternWork v := by
    simp only [V.scaled, patternWork, mul_sum]
    push_cast
    exact sum_congr rfl fun i _ => by ring
  rw [e] at h
  have hr0 : (0 : ℝ) ≤ V.req := by exact_mod_cast V.required.1
  have hr1 : (V.req : ℝ) ≤ V.μ := by exact_mod_cast V.required.2
  have hD : 0 ≤ ∑ j, V.frame.frame.dissipation v V.frame.capacity j :=
    sum_nonneg fun j _ => V.frame.frame.dissipation_nonneg v j
      ((V.frame.strong j).1.2.1.le)
  rcases le_or_gt 0 (V.patternWork v) with hp | hp
  · nlinarith
  · nlinarith

/-- **No state within the strengths carries more than `upper × p`**: if forces `s` in
equilibrium with `μ' × p` plus reactions `r` at the supports pass the strength check with the
same axial and bending strengths, then `μ' ≤ upper`. -/
theorem le_upper {μ' : ℚ} {s : Frame.State V.frame.n V.frame.m}
    {c : Frame.Capacity V.frame.m} {r : Fin V.frame.n → Fin 3 → ℚ}
    (h : V.frame.frame.Equilibrium s) (hc : V.frame.frame.StrengthOK s c)
    (ha : c.axial = V.frame.capacity.axial) (hb : c.bending = V.frame.capacity.bending)
    (hr : ∀ i k, V.frame.restrained i k = false → r i k = 0)
    (hs : ∀ i, s.px i = μ' * V.pattern i 0 + r i 0 ∧ s.py i = μ' * V.pattern i 1 + r i 1 ∧
      s.pm i = μ' * V.pattern i 2 + r i 2) :
    μ' ≤ V.upper := by
  set q := Frame.ofQ V.motion
  have hst := V.frame.frame.static q h hc
  have hw : Frame.loadWork q s = (μ' : ℝ) * ((Frame.workQ V.motion V.pattern : ℚ) : ℝ) := by
    rw [Frame.workQ_eq, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    obtain ⟨a0, a1, a2⟩ := hs i
    have z (k : Fin 3) : (r i k : ℝ) * (V.motion i k : ℝ) = 0 := by
      cases hk : V.frame.restrained i k
      · simp [hr i k hk]
      · simp [V.fixed i k hk]
    simp only [q, Frame.ofQ, a0, a1, a2]
    push_cast
    linear_combination z 0 + z 1 + z 2
  have hD : ∑ j, V.frame.frame.dissipation q c j ≤
      (((List.ofFn fun j => V.frame.frame.dissUpQ V.motion V.frame.capacity (V.lenUp j) j).sum
        : ℚ) : ℝ) := by
    rw [List.sum_ofFn, Rat.cast_sum]
    refine sum_le_sum fun j _ => ?_
    rw [V.frame.frame.dissipation_congr q ha hb]
    obtain ⟨⟨hl, ha', -⟩, -⟩ := V.frame.strong j
    exact V.frame.frame.dissipation_le_dissUpQ V.motion _ hl (V.lengths j).1 (V.lengths j).2
      ha'.le
  have hp : (0 : ℝ) < ((Frame.workQ V.motion V.pattern : ℚ) : ℝ) := by
    exact_mod_cast V.positive
  have key : (μ' : ℝ) ≤ ((V.upper : ℚ) : ℝ) := by
    rw [upper, Rat.cast_div, le_div_iff₀ hp]
    linarith
  exact_mod_cast key

end VerifiedFrameCollapse

end Englib.Cert
