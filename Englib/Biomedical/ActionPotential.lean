/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Biomedical.ActionPotential.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Activation time, action potential duration and conduction velocity

Cardiac simulations are compared with each other and with experiments through a few quantities
read off voltage traces: the **activation time** (when the membrane potential first passes
through a threshold, 0 mV in the N-version benchmark of Niederer et al., Phil. Trans. R. Soc. A
369 (2011) 4331–4351, Section 3(f)), the **action potential duration** `APD_x` (from activation
to the time the voltage falls back by the fraction `x` of its amplitude; APD90 and APD50 in ten
Tusscher and Panfilov, Am. J. Physiol. 291 (2006) H1088–H1100) and the **conduction velocity**
(distance over the difference of activation times). This file proves what the definitions of
`Englib.Biomedical.ActionPotential.Defs` compute, on traces sampled at increasing times and
interpolated linearly between samples.

## Main statements

* `ActionPotential.crossUp_spec`: the crossing found is the first: every earlier sample is below
  the threshold, the first one at or above it follows.
* `ActionPotential.lerpTime_spec`: the interpolated time lies in the segment, and the line
  through the two samples takes the threshold there.
* `ActionPotential.activation_spec`: **the activation time is the first time the interpolated
  trace reaches the threshold**: the samples before the crossing are below it.
* `ActionPotential.crossDown_spec`, `repolarization_spec`: the same, from above, after the peak.
* `ActionPotential.velocityOk_sound`: **the velocity check gives `|c − d / Δt| ≤ tol`**, with
  `d` the Euclidean distance.

## Implementation notes

Linear interpolation between samples is an assumption about the trace: a coarse sampling of a
fast upstroke moves the activation time by up to one sampling interval. A threshold crossed
between two samples is found only if one sample is below it and the next at or above.

## Tags

cardiac electrophysiology, activation time, action potential duration, APD90, conduction
velocity, quantity of interest

## Summary

- Contents: activation time, action potential duration and conduction velocity from traces
- Results: **each is the first crossing of the interpolated trace**; velocity within tolerance

## Field

ANZSRC 2020 `400306`
-/

@[expose] public section

namespace Englib.ActionPotential

/-- **The crossing found is the first one**: the trace is `pre ++ p :: q :: rest`, every sample
of `pre` and `p` is below `θ`, and `q` is at or above it. -/
theorem crossUp_spec {θ : ℚ} : ∀ {s : List Sample} {p q : Sample}, crossUp θ s = some (p, q) →
    ∃ pre rest, s = pre ++ p :: q :: rest ∧ (∀ r ∈ pre, r.2 < θ) ∧ p.2 < θ ∧ θ ≤ q.2
  | [], _, _, h => by simp [crossUp] at h
  | [_], _, _, h => by simp [crossUp] at h
  | a :: b :: rest, p, q, h => by
    simp only [crossUp] at h
    split_ifs at h with h1 h2
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rest, by simp, by simp, h1, h2⟩
    · obtain ⟨pre, rest', e, hpre, hp, hq⟩ := crossUp_spec h
      refine ⟨a :: pre, rest', by simp [e], ?_, hp, hq⟩
      intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact h1
      · exact hpre r hr

/-- **The crossing from above found is the first one.** -/
theorem crossDown_spec {θ : ℚ} : ∀ {s : List Sample} {p q : Sample},
    crossDown θ s = some (p, q) →
    ∃ pre rest, s = pre ++ p :: q :: rest ∧ (∀ r ∈ pre, θ < r.2) ∧ θ < p.2 ∧ q.2 ≤ θ
  | [], _, _, h => by simp [crossDown] at h
  | [_], _, _, h => by simp [crossDown] at h
  | a :: b :: rest, p, q, h => by
    simp only [crossDown] at h
    split_ifs at h with h1 h2
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rest, by simp, by simp, h1, h2⟩
    · obtain ⟨pre, rest', e, hpre, hp, hq⟩ := crossDown_spec h
      refine ⟨a :: pre, rest', by simp [e], ?_, hp, hq⟩
      intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact h1
      · exact hpre r hr

/-- In an increasing trace, two consecutive samples have increasing times. -/
theorem Increasing.consecutive : ∀ {pre : List Sample} {p q : Sample} {rest : List Sample},
    Increasing (pre ++ p :: q :: rest) → p.1 < q.1
  | [], _, _, _, h => h.1
  | [_], _, _, _, h => h.2.1
  | _ :: b :: pre, _, _, _, h => Increasing.consecutive (pre := b :: pre) h.2

/-- **The interpolated time lies in the segment, and the line through `p` and `q` takes the
value `θ` there**, when `θ` lies between their values and their times increase. -/
theorem lerpTime_spec {θ : ℚ} {p q : Sample} (ht : p.1 < q.1) (hv : p.2 ≠ q.2)
    (hθ : (p.2 ≤ θ ∧ θ ≤ q.2) ∨ (q.2 ≤ θ ∧ θ ≤ p.2)) :
    p.1 ≤ lerpTime θ p q ∧ lerpTime θ p q ≤ q.1 ∧
      p.2 + (q.2 - p.2) * (lerpTime θ p q - p.1) / (q.1 - p.1) = θ := by
  have hd : q.1 - p.1 ≠ 0 := sub_ne_zero.2 ht.ne'
  have hv' : q.2 - p.2 ≠ 0 := sub_ne_zero.2 hv.symm
  have hfrac : 0 ≤ (θ - p.2) / (q.2 - p.2) ∧ (θ - p.2) / (q.2 - p.2) ≤ 1 := by
    rcases hθ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hlt : p.2 < q.2 := lt_of_le_of_ne (h1.trans h2) hv
      have hpos : 0 < q.2 - p.2 := sub_pos.2 hlt
      exact ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).2 (by linarith)⟩
    · have hlt : q.2 < p.2 := lt_of_le_of_ne (h1.trans h2) (Ne.symm hv)
      have hneg : q.2 - p.2 < 0 := sub_neg.2 hlt
      exact ⟨div_nonneg_of_nonpos (by linarith) hneg.le, (div_le_one_of_neg hneg).2 (by linarith)⟩
  have e : lerpTime θ p q = p.1 + (θ - p.2) / (q.2 - p.2) * (q.1 - p.1) := by
    unfold lerpTime; ring
  have hpos : 0 < q.1 - p.1 := sub_pos.2 ht
  refine ⟨?_, ?_, ?_⟩
  · rw [e]; nlinarith [hfrac.1]
  · rw [e]; nlinarith [hfrac.2]
  · rw [e]; field_simp; ring

/-- **The activation time is the first time the interpolated trace reaches `θ`**: the trace is
`pre ++ p :: q :: rest` with every sample of `pre` and `p` below `θ`, `q` at or above it, and
the activation time is where the segment from `p` to `q` reaches `θ`, between their times. -/
theorem activation_spec {θ t : ℚ} {s : List Sample} (hs : Increasing s)
    (h : activation θ s = some t) :
    ∃ pre p q rest, s = pre ++ p :: q :: rest ∧ (∀ r ∈ pre, r.2 < θ) ∧ p.2 < θ ∧ θ ≤ q.2 ∧
      p.1 ≤ t ∧ t ≤ q.1 ∧ p.2 + (q.2 - p.2) * (t - p.1) / (q.1 - p.1) = θ := by
  unfold activation at h
  obtain ⟨⟨p, q⟩, hc, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨pre, rest, e, hpre, hp, hq⟩ := crossUp_spec hc
  have ht : p.1 < q.1 := Increasing.consecutive (e ▸ hs)
  have hl := lerpTime_spec (θ := θ) ht (by intro h; linarith) (Or.inl ⟨hp.le, hq⟩)
  exact ⟨pre, p, q, rest, e, hpre, hp, hq, hl.1, hl.2.1, hl.2.2⟩

/-- An increasing trace stays increasing from its peak on. -/
theorem Increasing.dropWhile (f : Sample → Bool) : ∀ {s : List Sample}, Increasing s →
    Increasing (s.dropWhile f)
  | [], _ => trivial
  | [a], _ => by simp only [List.dropWhile]; split <;> trivial
  | a :: b :: rest, h => by
    simp only [List.dropWhile]
    split
    · exact Increasing.dropWhile f h.2
    · exact h

/-- **The repolarization time is the first time after the peak the interpolated trace falls to
the level `repLevel x`.** -/
theorem repolarization_spec {x t : ℚ} {s : List Sample} (hs : Increasing s)
    (h : repolarization x s = some t) :
    ∃ pre p q rest, fromPeak s = pre ++ p :: q :: rest ∧ (∀ r ∈ pre, repLevel x s < r.2) ∧
      repLevel x s < p.2 ∧ q.2 ≤ repLevel x s ∧ p.1 ≤ t ∧ t ≤ q.1 ∧
      p.2 + (q.2 - p.2) * (t - p.1) / (q.1 - p.1) = repLevel x s := by
  unfold repolarization at h
  obtain ⟨⟨p, q⟩, hc, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨pre, rest, e, hpre, hp, hq⟩ := crossDown_spec hc
  have hinc : Increasing (fromPeak s) := Increasing.dropWhile _ hs
  have ht : p.1 < q.1 := Increasing.consecutive (e ▸ hinc)
  have hl := lerpTime_spec (θ := repLevel x s) ht (by intro h; linarith) (Or.inr ⟨hq, hp.le⟩)
  exact ⟨pre, p, q, rest, e, hpre, hp, hq, hl.1, hl.2.1, hl.2.2⟩

/-- **The action potential duration is the repolarization time minus the activation time.** -/
theorem apd_eq {θ x d : ℚ} {s : List Sample} (h : apd θ x s = some d) :
    ∃ a r, activation θ s = some a ∧ repolarization x s = some r ∧ d = r - a := by
  unfold apd at h
  split at h
  · rename_i a r ha hr
    simp only [Option.some.injEq] at h
    exact ⟨a, r, ha, hr, h.symm⟩
  · simp at h

/-- **The velocity check is sound**: `|c − √d² / Δt| ≤ tol`. -/
theorem velocityOk_sound {d2 dt c tol : ℚ} (h : VelocityOk d2 dt c tol) :
    |(c : ℝ) - √(d2 : ℝ) / dt| ≤ tol := by
  obtain ⟨hdt, htol, hc, hlo, hhi⟩ := h
  have hdt' : (0 : ℝ) < dt := by exact_mod_cast hdt
  have hlo' : (((c - tol) * dt) ^ 2 : ℝ) ≤ d2 := by
    have : ((c - tol) ^ 2 * dt ^ 2 : ℚ) ≤ d2 := hlo
    have : (((c - tol) ^ 2 * dt ^ 2 : ℚ) : ℝ) ≤ d2 := by exact_mod_cast this
    push_cast at this; nlinarith
  have hhi' : (d2 : ℝ) ≤ ((c + tol) * dt) ^ 2 := by
    have : (((c + tol) ^ 2 * dt ^ 2 : ℚ) : ℝ) ≥ d2 := by exact_mod_cast hhi
    push_cast at this; nlinarith
  have hc' : (0 : ℝ) ≤ c - tol := by exact_mod_cast hc
  have htol' : (0 : ℝ) ≤ tol := by exact_mod_cast htol
  have s1 : ((c : ℝ) - tol) * dt ≤ √(d2 : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ((c : ℝ) - tol) * dt)]
    exact Real.sqrt_le_sqrt hlo'
  have s2 : √(d2 : ℝ) ≤ ((c : ℝ) + tol) * dt := by
    rw [← Real.sqrt_sq (by nlinarith : (0 : ℝ) ≤ ((c : ℝ) + tol) * dt)]
    exact Real.sqrt_le_sqrt hhi'
  rw [abs_le]
  constructor
  · have : √(d2 : ℝ) / dt ≤ (c : ℝ) + tol := (div_le_iff₀ hdt').2 s2
    linarith
  · have : (c : ℝ) - tol ≤ √(d2 : ℝ) / dt := (le_div_iff₀ hdt').2 s1
    linarith

end Englib.ActionPotential
