/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Statistics.ShiftMonitor
public import Englib.Core.Statistics.ShiftMonitor

/-!
# Shift monitor certificates: what a verified one means

The theorems about verified `conformal-shift-monitor` certificates that need Mathlib, apart from
the checker so that the checker runs without it.

## Main statements

* `Cert.VerifiedShiftMonitor.due`, `Cert.VerifiedShiftMonitor.not_due`: whether the alarm of the
  rule is due in the log, and where first.
* `Cert.VerifiedShiftMonitor.false_alarm`: the probability that the rule is ever wrong.
-/

@[expose] public section

open MeasureTheory

namespace Englib.Cert.VerifiedShiftMonitor

variable (V : VerifiedShiftMonitor) (z : ℕ → ℚ ×ₗ ℕ)

/-- **The alarm is due at the given item, and at none before it**: for any sequence that begins
with the items of the log, the rule raises its alarm within the reference items and the
monitored ones up to the one at position `p` (from 0), and not within fewer items. -/
theorem due (hz : ∀ i (h : i < V.log.length), z i = (V.log[i]).key) {p : ℕ}
    (hp : V.alarm = some p) (n : ℕ) :
    ShiftMonitor.Alarm V.reference V.risk z n ↔ V.reference + p + 1 ≤ n := by
  have hr := ShiftMonitor.run_right V.reference _
    (ShiftMonitor.unit_lt_alarmLevel V.risk_mem.1 V.risk_mem.2) V.log z hz
  have ho := V.outcome
  generalize ShiftMonitor.run V.reference (ShiftMonitor.alarmLevel V.risk) V.log = o at hr ho
  cases o with
  | tie k => exact ho.elim
  | quiet m => exact absurd (hp.symm.trans ho.2) (by simp)
  | alarm m =>
    obtain ⟨t, _, hm, hd, hl, hs⟩ := hr
    have hit := ho.2
    rw [hp, hm, ShiftMonitor.stateAfter, ShiftMonitor.items_foldl,
      ShiftMonitor.length_rankList] at hit
    have ht : V.reference + p + 1 = t := by
      simpa [ShiftMonitor.start] using hit
    rw [ht]
    refine ⟨fun ⟨s, hsn, _, h⟩ => ?_, fun h => ⟨t, h, hd, hl⟩⟩
    by_contra hn
    exact absurd h (not_le.mpr (hs s (by omega)))

/-- **No alarm is due in the log**: for any sequence that begins with the items of the log, the
rule raises no alarm within them. -/
theorem not_due (hz : ∀ i (h : i < V.log.length), z i = (V.log[i]).key) (hp : V.alarm = none) :
    ¬ ShiftMonitor.Alarm V.reference V.risk z V.log.length := by
  have hr := ShiftMonitor.run_right V.reference _
    (ShiftMonitor.unit_lt_alarmLevel V.risk_mem.1 V.risk_mem.2) V.log z hz
  have ho := V.outcome
  generalize ShiftMonitor.run V.reference (ShiftMonitor.alarmLevel V.risk) V.log = o at hr ho
  cases o with
  | tie k => exact ho.elim
  | alarm m => exact absurd ho.2 (by simp [hp])
  | quiet m =>
    rintro ⟨s, hs, _, h⟩
    exact absurd h (not_le.mpr (hr.2.2 s hs))

/-- **The false-alarm rate**: `S` gives the items of an outcome, in order (a score and the number
that orders equal scores), the reference ones first. If nothing changed, so that they are
exchangeable, the probability that the rule of the certificate *ever* raises an alarm, however
long the log grows, is at most `risk`. The probability is over whole logs, not that the alarm of
this log is false; that the items are exchangeable is a hypothesis here and evidence for a
certificate. -/
theorem false_alarm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Ω → ℕ → ShiftMonitor.Item) (hS : ∀ i, Measurable fun ω => S ω i)
    (hex : ShiftMonitor.Exchangeable μ S) :
    μ {ω | ∃ n, ShiftMonitor.Alarm V.reference V.risk (fun i => (S ω i).key) n} ≤
      ENNReal.ofReal V.risk :=
  ShiftMonitor.measure_alarm_le μ S hS hex ShiftMonitor.Item.key V.reference V.risk_mem.1

end Englib.Cert.VerifiedShiftMonitor
