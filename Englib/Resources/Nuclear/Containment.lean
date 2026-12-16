/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Resources.Nuclear.Containment.Defs
public import Englib.Core.Validity
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Containment building

Pressure after a release of steam, and slow leaks.

## Main definitions

* `Nuclear.Containment`; `pressure`: air and steam as ideal gases.
* `Nuclear.Containment.Check`: within the design pressure, with a proof of being in range.
* `Nuclear.remaining`: gas left after some days of leak.

## Main statements

* `Nuclear.Containment.pressure_le`: less steam or colder gas, no more pressure.
* `Nuclear.Containment.real_le_design`: the check bounds the real pressure.
* `Nuclear.lost_le`: the loss is at most the daily fraction times the days.

## Implementation notes

One well mixed volume of constant size, absolute temperatures. That the ideal gas law does
not underestimate the real pressure (`hreal`) is **evidence, inside the tested range
only**. Local pressure, hydrogen combustion, heating by structures and the strength of the
walls are not covered. The mass of steam and the highest temperature are inputs.

## Tags

containment, pressure, steam release, leak rate, range of validity

## Summary

- Contents: pressure after a steam release; leaks
- Results: within the design pressure; bound of the loss

## Field

ANZSRC 2020 `401906`
-/

@[expose] public section

namespace Englib

namespace Nuclear

namespace Containment

/-- Less steam and colder gas, no more pressure. -/
theorem pressure_le {c : Containment} (h : c.Sound) {m m' T T' : ℚ} (hm : 0 ≤ m) (hT : 0 ≤ T)
    (hmm : m ≤ m') (hTT : T ≤ T') : c.pressure m T ≤ c.pressure m' T' := by
  obtain ⟨hV, hp, h0, hR⟩ := h
  have hm' : 0 ≤ m' * c.steamConstant := mul_nonneg (hm.trans hmm) hR
  unfold pressure
  gcongr

/-- **The real pressure is within the design one**, for any smaller release and
temperature. `hreal` is the evidence, needed inside the range only. -/
theorem real_le_design {c : Containment} {tests : List Validity.Point} {use : Validity.Point}
    {m M T Tmax design real : ℚ} (h : c.Check tests use M Tmax design) (hm : 0 ≤ m)
    (hT : 0 ≤ T) (hmM : m ≤ M) (hTT : T ≤ Tmax)
    (hreal : Validity.InHull tests use → real ≤ c.pressure m T) : real ≤ design :=
  (hreal h.1).trans ((pressure_le h.2.1 hm hT hmM hTT).trans h.2.2)

/-- **Outside the tests: refused.** -/
theorem not_check_of_not_inHull {c : Containment} {tests : List Validity.Point}
    {use : Validity.Point} {m T design : ℚ} (h : ¬ Validity.InHull tests use) :
    ¬ c.Check tests use m T design := fun hc => h hc.1

end Containment

/-- The loss is at most `n` times the daily fraction. -/
theorem lost_le {M r : ℚ} (hM : 0 ≤ M) (hr : r ≤ 1) (n : ℕ) :
    M - remaining M r n ≤ n * r * M := by
  have h := one_add_mul_le_pow (show (-2 : ℚ) ≤ -r by linarith) n
  have h1 := mul_le_mul_of_nonneg_left h hM
  have e : (1 + -r) = 1 - r := by ring
  rw [e] at h1
  unfold remaining
  linarith

end Nuclear

end Englib
