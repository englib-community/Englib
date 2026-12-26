/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Statistics.ConformalGroups
public import Englib.Core.Statistics.ConformalGroups

/-!
# Conformal certificates by group: what a verified one means

The theorems about verified `conformal-groups` and `conformal-alarm` certificates that need
Mathlib, apart from the checker so that the checker runs without it.

## Main statements

* `Cert.CalibratedGroup.coverage`, `Cert.CalibratedGroup.false_alarm`: the promises within a
  group.
* `Cert.CalibratedGroup.pvalue_le`: a score above the threshold has a small conformal p-value.
* `Cert.VerifiedConformalGroups.mem_set`, `Cert.VerifiedConformalAlarm.mem_alarms`: the computed
  sets and alarms.
-/

@[expose] public section

open MeasureTheory

namespace Englib.Cert

theorem allowed_iff (q : Option ℚ) (x : ℚ) : allowed q x = true ↔ Statistics.Allowed q x := by
  cases q <;> simp [allowed, Statistics.Allowed]

namespace CalibratedGroup

variable (G : CalibratedGroup)

/-- **Coverage within the group.** `S` gives `n` calibration items (of all the groups) and, last,
a new item: each a score (of its true answer) and a group. They are exchangeable. `qhat` is the
rule that computes the threshold of group `g`, or none, from the calibration items, and leaves at
least the conformal rank of the group's scores at or below it, as the certificate's threshold does
for the certificate's scores (`enough`). Then the new item is in group `g` with an allowed score
with probability at least `1 − α` times that of being in group `g`: within the group, the true
answer is in the prediction set with probability at least `1 − α`. How many items fall in the
group is random. That the items are exchangeable is a hypothesis here and evidence for a
certificate. -/
theorem coverage {Ω Γ : Type*} [DecidableEq Γ] [MeasurableSpace Γ] [Countable Γ]
    [MeasurableSingletonClass Γ] [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (S : Ω → Fin (n + 1) → ℚ × Γ) (hS : Measurable S)
    (hex : ∀ σ : Equiv.Perm (Fin (n + 1)), μ.map (fun ω => S ω ∘ σ) = μ.map S) (g : Γ)
    (qhat : (Fin n → ℚ × Γ) → Option ℚ) (hq : Statistics.GroupRule g G.risk qhat) :
    (1 - (G.risk : ℝ)) * μ.real {ω | (S ω (Fin.last n)).2 = g} ≤
      μ.real {ω | (S ω (Fin.last n)).2 = g ∧
        Statistics.Allowed (qhat fun j => S ω j.castSucc) (S ω (Fin.last n)).1} :=
  Statistics.exchangeable_group_coverage μ S hS hex g G.risk_mem.1.le qhat hq

/-- **The rate of false alarms within the group**: in the setting of `coverage`, with the score of
the input itself, the new input is in group `g` and scores above the threshold with probability
at most `α` times that of being in group `g`. An input exchangeable with the calibration ones is
not unusual, so that alarm is false. -/
theorem false_alarm {Ω Γ : Type*} [DecidableEq Γ] [MeasurableSpace Γ] [Countable Γ]
    [MeasurableSingletonClass Γ] [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (S : Ω → Fin (n + 1) → ℚ × Γ) (hS : Measurable S)
    (hex : ∀ σ : Equiv.Perm (Fin (n + 1)), μ.map (fun ω => S ω ∘ σ) = μ.map S) (g : Γ)
    (qhat : (Fin n → ℚ × Γ) → Option ℚ) (hq : Statistics.GroupRule g G.risk qhat) :
    μ.real {ω | (S ω (Fin.last n)).2 = g ∧
        ¬ Statistics.Allowed (qhat fun j => S ω j.castSucc) (S ω (Fin.last n)).1} ≤
      (G.risk : ℝ) * μ.real {ω | (S ω (Fin.last n)).2 = g} :=
  Statistics.exchangeable_group_alarm μ S hS hex g G.risk_mem.1.le qhat hq

/-- **A score above the threshold of the group has a conformal p-value of at most `α`** among the
group's calibration scores: at most that share of the items, the input included, score as
high. -/
theorem pvalue_le {t x : ℚ} (ht : G.threshold = some t) (hx : t < x) :
    Statistics.conformalPValue G.scores x ≤ G.risk :=
  Statistics.conformalPValue_le (G.enough t ht) hx

end CalibratedGroup

/-- **The prediction set of an item** holds exactly the answers whose score is allowed by the
threshold that applies to them: that of their own class, or of the item's region. -/
theorem VerifiedConformalGroups.mem_set (V : VerifiedConformalGroups) (t : GroupTest) (y : ℕ) :
    y ∈ V.set t ↔ ∃ h : y < t.scores.length, Statistics.Allowed (V.threshold t y) t.scores[y] := by
  simp only [VerifiedConformalGroups.set, List.mem_map, List.mem_filter, Prod.exists,
    exists_eq_right, List.mem_zipIdx_iff_getElem?, allowed_iff]
  constructor
  · rintro ⟨x, hx, hq⟩
    obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.mp (by simpa using hx)
    exact ⟨h, hq⟩
  · rintro ⟨h, hq⟩
    exact ⟨t.scores[y], by simp [h], hq⟩

/-- **The alarms** are exactly the inputs whose score is above the threshold of their group. -/
theorem VerifiedConformalAlarm.mem_alarms (V : VerifiedConformalAlarm) (i : ℕ) :
    i ∈ V.alarms ↔ ∃ h : i < V.inputs.length, ∃ G t, V.groups[(V.inputs[i]).2]? = some G ∧
      G.threshold = some t ∧ t < (V.inputs[i]).1 := by
  have hb : ∀ (q : Option ℚ) (x : ℚ), (!allowed q x) = true ↔ ∃ t, q = some t ∧ t < x := by
    intro q x
    cases q <;> simp [allowed]
  simp only [VerifiedConformalAlarm.alarms, List.mem_map, List.mem_filter, Prod.exists,
    exists_eq_right, List.mem_zipIdx_iff_getElem?, hb, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨x, g, hx, t, ⟨G, hG, ht⟩, hlt⟩
    obtain ⟨h, he⟩ := List.getElem?_eq_some_iff.mp (by simpa using hx)
    exact ⟨h, G, t, by rw [he]; exact hG, ht, by rw [he]; exact hlt⟩
  · rintro ⟨h, G, t, hG, ht, hlt⟩
    exact ⟨(V.inputs[i]).1, (V.inputs[i]).2, by simp [h], t, ⟨G, hG, ht⟩, hlt⟩

end Englib.Cert
