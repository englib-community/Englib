/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Biomedical.ActivationTimes
public import Englib.Biomedical.ActionPotential
public import Englib.Core.Elementary.RatAbs

/-!
# Activation time certificates: meaning

What a verified `activation-times` certificate proves (`Englib.Cert.Biomedical.ActivationTimes`
runs the check without Mathlib).

## Main statements

* `Cert.VerifiedActivation.activation_within`: **each claimed activation time is within the
  tolerance of the first time the interpolated trace reaches the threshold**.
* `Cert.VerifiedActivation.apd_within`: **each claimed `APD_x` is within the tolerance of the
  repolarization time after the peak minus the activation time**.
* `Cert.VerifiedActivation.velocity_within`: **each claimed velocity is within its tolerance of
  the distance between the points over the difference of their activation times**.
-/

@[expose] public section

namespace Englib.Cert

open Englib.ActionPotential

/-- **Each claimed activation time is within the tolerance of the first time the interpolated
trace reaches the threshold**: the samples before the crossing are below it, and the computed
time lies on the segment that crosses it. -/
theorem VerifiedActivation.activation_within (V : VerifiedActivation) {tr : TraceQ}
    (h : tr ∈ V.traces) :
    ∃ t, activation V.θ tr.samples = some t ∧ |t - tr.act| ≤ V.tol ∧
      ∃ pre p q rest, tr.samples = pre ++ p :: q :: rest ∧ (∀ r ∈ pre, r.2 < V.θ) ∧
        p.2 < V.θ ∧ V.θ ≤ q.2 ∧ p.1 ≤ t ∧ t ≤ q.1 ∧
        p.2 + (q.2 - p.2) * (t - p.1) / (q.1 - p.1) = V.θ := by
  obtain ⟨hinc, hsome, hle, -⟩ := V.ok tr h
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hsome
  refine ⟨t, ht, ?_, activation_spec hinc ht⟩
  have : actOf V.θ tr = t := by simp [actOf, ht]
  rw [← this, ← Rat.abs_eq_abs]
  exact hle

/-- **Each claimed `APD_x` is within the tolerance of the computed one**: the repolarization
time (the first time after the peak the interpolated trace falls to `repLevel x`) minus the
activation time. -/
theorem VerifiedActivation.apd_within (V : VerifiedActivation) {tr : TraceQ}
    (h : tr ∈ V.traces) {x c : ℚ} (hx : tr.apd = some (x, c)) :
    ∃ a r, activation V.θ tr.samples = some a ∧ repolarization x tr.samples = some r ∧
      |(r - a) - c| ≤ V.tol := by
  obtain ⟨-, -, -, happ⟩ := V.ok tr h
  obtain ⟨hsome, hle⟩ := happ (x, c) (by simp [hx])
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨a, r, ha, hr, rfl⟩ := apd_eq hd
  refine ⟨a, r, ha, hr, ?_⟩
  have : (apd V.θ x tr.samples).getD 0 = r - a := by simp [hd]
  rw [← Rat.abs_eq_abs, ← this]
  exact hle

/-- **Each claimed velocity is within its tolerance of the distance between the two points over
the difference of their computed activation times.** -/
theorem VerifiedActivation.velocity_within (V : VerifiedActivation) {v : VelQ}
    (h : v ∈ V.vels) :
    |(v.c : ℝ) - √(dist2 (V.traces.getD v.i TraceQ.empty).pos
        (V.traces.getD v.j TraceQ.empty).pos : ℝ) /
      (actOf V.θ (V.traces.getD v.j TraceQ.empty) - actOf V.θ (V.traces.getD v.i TraceQ.empty) :
        ℚ)| ≤ v.tol :=
  velocityOk_sound (V.okVel v h)

end Englib.Cert
