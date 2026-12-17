/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Equations.Root
public import Englib.Core.Formula.Slope

/-!
# Root certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.inBox_update`.
* `Cert.VerifiedRoot.exists_root`.
* `Cert.VerifiedRoot.existsUnique`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert


/-- If `x` lies in the box, so does `x` with input `k` changed to `t` in its range. -/
lemma inBox_update {box : Array (Interval ℚ)} {x : ℕ → ℝ} (hx : Formula.InBox box x) {k : ℕ}
    (hk : k < box.size) {t : ℝ} (ht : Interval.Mem t (Formula.toR box[k])) :
    Formula.InBox box (Function.update x k t) := by
  intro j hj
  by_cases hjk : j = k
  · subst hjk
    simpa using ht
  · simpa [Function.update_of_ne hjk] using hx j hj

end Englib.Cert

namespace Englib.Cert


/-- **For every value of the other inputs in their ranges, the formula is 0 for some value of the
unknown in its range.** -/
theorem VerifiedRoot.exists_root (V : VerifiedRoot) {x : ℕ → ℝ} (hx : Formula.InBox V.box x) :
    ∃ t ∈ Set.Icc ((V.box[V.k]'V.hk).lo : ℝ) (V.box[V.k]'V.hk).hi,
      V.f.eval (Function.update x V.k t) = 0 := by
  have h_V_hI := V.hI
  simp only [Englib.Formula.encloseQ_eq] at h_V_hI
  have h_V_ha := V.ha
  simp only [Englib.Formula.encloseQ_eq] at h_V_ha
  have h_V_hb := V.hb
  simp only [Englib.Formula.encloseQ_eq] at h_V_hb
  have hab : ((V.box[V.k]'V.hk).lo : ℝ) ≤ (V.box[V.k]'V.hk).hi := by exact_mod_cast V.ok.1
  have hin : ∀ t ∈ Set.Icc ((V.box[V.k]'V.hk).lo : ℝ) (V.box[V.k]'V.hk).hi,
      Formula.InBox V.box (Function.update x V.k t) := fun t ht => inBox_update hx V.hk ht
  have hend : ∀ c : ℚ, Formula.InBox V.box (Function.update x V.k c) →
      Formula.InBox (V.box.set V.k ⟨c, c⟩ V.hk) (Function.update x V.k c) := fun c hc =>
    Formula.inBox_set hc V.hk (by simp [Formula.toR, Interval.Mem])
  have hA := Formula.mem_enclose (hend _ (hin _ ⟨le_rfl, hab⟩)) V.f h_V_ha
  have hB := Formula.mem_enclose (hend _ (hin _ ⟨hab, le_rfl⟩)) V.f h_V_hb
  refine Formula.exists_root hab hin h_V_hI ?_
  have eA1 : (Formula.toR V.Ja).hi = (V.Ja.hi : ℝ) := rfl
  have eA2 : (Formula.toR V.Ja).lo = (V.Ja.lo : ℝ) := rfl
  have eB1 : (Formula.toR V.Jb).hi = (V.Jb.hi : ℝ) := rfl
  have eB2 : (Formula.toR V.Jb).lo = (V.Jb.lo : ℝ) := rfl
  rcases V.ok.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨hA.2.trans ?_, le_trans ?_ hB.1⟩
    · rw [eA1]; exact_mod_cast h1
    · rw [eB2]; exact_mod_cast h2
  · right
    refine ⟨le_trans ?_ hA.1, hB.2.trans ?_⟩
    · rw [eA2]; exact_mod_cast h1
    · rw [eB1]; exact_mod_cast h2

end Englib.Cert

namespace Englib.Cert


/-- **With `"unique": true`, the root is the only one in the range**, for every value of the other
inputs in their ranges. -/
theorem VerifiedRoot.existsUnique (V : VerifiedRoot) (hu : V.unique = true) {x : ℕ → ℝ}
    (hx : Formula.InBox V.box x) :
    ∃! t, t ∈ Set.Icc ((V.box[V.k]'V.hk).lo : ℝ) (V.box[V.k]'V.hk).hi ∧
      V.f.eval (Function.update x V.k t) = 0 := by
  have h_V_hD := V.hD
  simp only [Englib.Formula.encloseQ_eq, Englib.Formula.monoSplitQ_eq,
      Englib.Formula.slopeQ_eq] at h_V_hD
  have h_V_hI := V.hI
  simp only [Englib.Formula.encloseQ_eq] at h_V_hI
  obtain ⟨t, ht, e⟩ := V.exists_root hx
  refine ⟨t, ⟨ht, e⟩, fun s ⟨hs, es⟩ => ?_⟩
  have hin : ∀ t ∈ Set.Icc ((V.box[V.k]'V.hk).lo : ℝ) (V.box[V.k]'V.hk).hi,
      Formula.InBox V.box (Function.update x V.k t) := fun t ht => inBox_update hx V.hk ht
  have ee := es.trans e.symm
  rcases h_V_hD hu with hD | hm
  swap
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := hin s hs
      have h2 := hin t ht
      rcases hm with hm | hm
      · have := Formula.before_of_monoSplit V.depth hm h1 h2 hlt
        simp only [Formula.Before, ite_true] at this; linarith
      · have := Formula.before_of_monoSplit V.depth hm h1 h2 hlt
        simp only [Formula.Before, Bool.false_eq_true, ite_false] at this; linarith
    · have h1 := hin t ht
      have h2 := hin s hs
      rcases hm with hm | hm
      · have := Formula.before_of_monoSplit V.depth hm h1 h2 hlt
        simp only [Formula.Before, ite_true] at this; linarith
      · have := Formula.before_of_monoSplit V.depth hm h1 h2 hlt
        simp only [Formula.Before, Bool.false_eq_true, ite_false] at this; linarith
  rcases hD.1 with hd | hd <;> rcases hD.2 with hp | hn
  · exact (Formula.strictMonoOn_of_diff hin h_V_hI hd hp).injOn hs ht ee
  · exact (Formula.strictAntiOn_of_diff hin h_V_hI hd hn).injOn hs ht ee
  · exact (Formula.strictMonoOn_of_slope hin hd hp).injOn hs ht ee
  · exact (Formula.strictAntiOn_of_slope hin hd hn).injOn hs ht ee

end Englib.Cert
