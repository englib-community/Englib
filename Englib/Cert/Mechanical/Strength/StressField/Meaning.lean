/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Mechanical.Strength.StressField
public import Englib.Mechanical.Strength.StressField

/-!
# What a verified `stress-field` certificate means

At every point, every value of the factors in their ranges gives a stress that meets the
criterion, and the peak reported is the greatest use of the limits, to a millionth.

## Main statements

* `Cert.VerifiedStressField.holds`: **the criterion, at every point, for every combination**.
* `Cert.VerifiedStressField.vonMises_le`, `tresca_le`, `principal_le`, `le_principal`,
  `druckerPrager_le`: the same for each criterion.
* `Cert.VerifiedStressField.holds_peak`, `peak_reached`: the peak bounds every point, and a
  combination at its point needs it.
* `Cert.VerifiedStressField.exists_inRange`: there is a combination, so the claim is not empty.
-/

@[expose] public section

namespace Englib.Cert.VerifiedStressField

open Englib.StressField Matrix

variable (V : VerifiedStressField)

/-- **At every point, for every value of the factors in their ranges, the stress is within the
peak** (a share of the limits, in millionths). -/
theorem holds_peak {p : ℕ} (hp : p < V.field.points) {f : ℕ → ℝ} (hf : V.field.InRange f) :
    V.field.crit.real.Holds (V.peak.1 / steps) (V.field.stress f p) :=
  Field.holds_of_peak V.valid V.isPeak hp hf

/-- **At every point, for every value of the factors in their ranges, the criterion holds.** -/
theorem holds {p : ℕ} (hp : p < V.field.points) {f : ℕ → ℝ} (hf : V.field.InRange f) :
    V.field.crit.real.Holds 1 (V.field.stress f p) := by
  refine (V.holds_peak hp hf).mono V.valid.1 ?_
  have hK : (0 : ℝ) < steps := by norm_num [steps]
  rw [div_le_one hK]
  exact_mod_cast V.within

/-- **The peak is reached**: unless it is 0, some combination at its point goes beyond one step
(a millionth of the limits) less. -/
theorem peak_reached (h : V.peak.1 ≠ 0) : ∃ f, V.field.InRange f ∧
    ¬ V.field.crit.real.Holds ((V.peak.1 - 1 : ℕ) / steps) (V.field.stress f V.peak.2) :=
  Field.exists_not_holds' V.valid V.isPeak (V.reached.resolve_left h) h

/-- Some value of the factors is in range: the claim is not empty. -/
theorem exists_inRange : ∃ f, V.field.InRange f := Field.exists_inRange V.valid

/-- **Von Mises**: the von Mises stress is at most the limit. -/
theorem vonMises_le {l : ℚ} (hc : V.field.crit = .mises l) {p : ℕ} (hp : p < V.field.points)
    {f : ℕ → ℝ} (hf : V.field.InRange f) : (V.field.stress f p).vonMises ≤ l := by
  have := V.holds hp hf
  rw [hc] at this
  simpa [Crit.real, Crit.map, Crit.Holds] using this

/-- **Tresca**: twice the shear stress is at most the limit, for every pair of orthogonal
directions. -/
theorem tresca_le {l : ℚ} (hc : V.field.crit = .tresca l) {p : ℕ} (hp : p < V.field.points)
    {f : ℕ → ℝ} (hf : V.field.InRange f) {n t : Fin 3 → ℝ} (hn : IsUnit3 n) (ht : IsUnit3 t)
    (hnt : n ⬝ᵥ t = 0) : 2 * |(V.field.stress f p).onPlane n t| ≤ l := by
  have := V.holds hp hf
  rw [hc] at this
  simpa using this n t hn ht hnt

/-- **Principal stress**: on every plane the normal stress is at most the limit of tension. -/
theorem principal_le {l : ℚ} {o : Option ℚ} (hc : V.field.crit = .principal (some l) o) {p : ℕ}
    (hp : p < V.field.points) {f : ℕ → ℝ} (hf : V.field.InRange f) {n : Fin 3 → ℝ}
    (hn : IsUnit3 n) : (V.field.stress f p).onPlane n n ≤ l := by
  have := V.holds hp hf
  rw [hc] at this
  simpa using this.1 l rfl n hn

/-- **Principal stress**: on every plane the normal stress is at least minus the limit of
compression. -/
theorem le_principal {l : ℚ} {o : Option ℚ} (hc : V.field.crit = .principal o (some l)) {p : ℕ}
    (hp : p < V.field.points) {f : ℕ → ℝ} (hf : V.field.InRange f) {n : Fin 3 → ℝ}
    (hn : IsUnit3 n) : -(l : ℝ) ≤ (V.field.stress f p).onPlane n n := by
  have := V.holds hp hf
  rw [hc] at this
  simpa using this.2 l rfl n hn

/-- **Drucker–Prager**: `α I₁ + √J₂ ≤ k` (`q` is 1 in every certificate). -/
theorem druckerPrager_le {a q l : ℚ} (hc : V.field.crit = .druckerPrager a q l) {p : ℕ}
    (hp : p < V.field.points) {f : ℕ → ℝ} (hf : V.field.InRange f) :
    a * (V.field.stress f p).trace + q * (V.field.stress f p).sqrtJ2 ≤ l := by
  have := V.holds hp hf
  rw [hc] at this
  simpa [Crit.real, Crit.map, Crit.Holds] using this

end Englib.Cert.VerifiedStressField
