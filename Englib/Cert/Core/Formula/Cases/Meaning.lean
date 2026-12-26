/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Formula.Cases
public import Englib.Cert.Core.Formula.Robust.Meaning
public import Englib.Core.Formula.CaseTable
public import Englib.Core.Formula.Derivative

/-!
# Formula case tables: complete, disjoint, defined, monotone, continuous: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.foldl_max_le`.
* `Cert.le_foldl_min`.
* `Cert.above_le`.
* `Cert.le_below`.
* `Cert.inBox_caseBox`.
* `Cert.unique`.
* `Cert.range`.
* `Cert.limits`.
* `Cert.strictMono`.
* `Cert.join`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

open CaseTable

/-- A running maximum of values at most `v` is at most `v`. -/
theorem foldl_max_le (v : ℝ) :
    ∀ (l : List (ℚ × Bool)) (m : ℚ), (m : ℝ) ≤ v → (∀ p ∈ l, (p.1 : ℝ) ≤ v) →
      ((l.foldl (fun m p => max m p.1) m : ℚ) : ℝ) ≤ v
  | [], _, hm, _ => hm
  | p :: l, m, hm, hl => by
    refine foldl_max_le v l _ ?_ fun q hq => hl q (List.mem_cons_of_mem _ hq)
    rw [Rat.cast_max]; exact max_le hm (hl p List.mem_cons_self)

end Englib.Cert

namespace Englib.Cert

open CaseTable

/-- A running minimum of values at least `v` is at least `v`. -/
theorem le_foldl_min (v : ℝ) :
    ∀ (l : List (ℚ × Bool)) (m : ℚ), v ≤ (m : ℝ) → (∀ p ∈ l, v ≤ (p.1 : ℝ)) →
      v ≤ ((l.foldl (fun m p => min m p.1) m : ℚ) : ℝ)
  | [], _, hm, _ => hm
  | p :: l, m, hm, hl => by
    refine le_foldl_min v l _ ?_ fun q hq => hl q (List.mem_cons_of_mem _ hq)
    rw [Rat.cast_min]; exact le_min hm (hl p List.mem_cons_self)

end Englib.Cert

namespace Englib.Cert

open CaseTable

/-- Above a lower end means at least its value. -/
theorem above_le {p : ℚ × Bool} {v : ℝ} (h : Above p v) : (p.1 : ℝ) ≤ v := by
  unfold Above at h; split_ifs at h; exacts [h.le, h]

end Englib.Cert

namespace Englib.Cert

open CaseTable

/-- Below an upper end means at most its value. -/
theorem le_below {p : ℚ × Bool} {v : ℝ} (h : Below p v) : v ≤ (p.1 : ℝ) := by
  unfold Below at h; split_ifs at h; exacts [h.le, h]

end Englib.Cert

namespace Englib.Cert

open CaseTable

/-- **Where a case applies, the inputs lie in its region.** -/
theorem inBox_caseBox {box : Array (Interval ℚ)} {cs : List Cond} {x : ℕ → ℝ}
    (hx : CaseTable.InBox box x) (ha : Applies cs x) : Formula.InBox (caseBox box cs) x := by
  intro k hk
  have hk' : k < box.size := by simpa [caseBox] using hk
  simp only [caseBox, Array.getElem_ofFn, Formula.toR, Interval.Mem]
  constructor
  · refine foldl_max_le _ _ _ (hx k hk').1 fun p hp => ?_
    simp only [List.mem_filterMap, List.mem_filter, beq_iff_eq] at hp
    obtain ⟨c, ⟨hc, rfl⟩, hpc⟩ := hp
    exact above_le ((ha c hc).1 p hpc)
  · refine le_foldl_min _ _ _ (hx k hk').2 fun p hp => ?_
    simp only [List.mem_filterMap, List.mem_filter, beq_iff_eq] at hp
    obtain ⟨c, ⟨hc, rfl⟩, hpc⟩ := hp
    exact le_below ((ha c hc).2 p hpc)

end Englib.Cert

namespace Englib.Cert.VerifiedFormulaCases

open CaseTable

variable (V : VerifiedFormulaCases)

/-- **Exactly one case applies at every point of the domain.** -/
theorem unique {x : ℕ → ℝ} (hx : CaseTable.InBox V.box x) :
    ∃! i : Fin V.cases.length, Applies V.cases[i].cond x := by
  obtain ⟨i, hi, hu⟩ := existsUnique_of_partitionOk (by rw [← partitionOkQ_eq]; exact V.part) hx
  refine ⟨⟨i, by simpa using i.isLt⟩, by simpa using hi, fun j hj => ?_⟩
  have := hu ⟨j, by simp⟩ (by simpa using hj)
  ext; simpa using congrArg Fin.val this

end Englib.Cert.VerifiedFormulaCases

namespace Englib.Cert.VerifiedFormulaCases

open CaseTable

variable (V : VerifiedFormulaCases)

/-- **Each formula has a range on its region**: for every point of the domain where the case
applies, the value lies in the range computed (so no divisor is 0 and no square root or
logarithm is taken of a range that goes below 0 there). -/
theorem range {c : CaseV} (hc : c ∈ V.cases) {x : ℕ → ℝ} (hx : CaseTable.InBox V.box x)
    (ha : Applies c.cond x) : ∃ I : Interval ℚ,
      Formula.enclose (caseBox V.box c.cond) c.f = some I ∧ (I.lo : ℝ) ≤ c.f.eval x ∧
        c.f.eval x ≤ I.hi := by
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 (V.defined c hc)
  rw [Formula.encloseQ_eq] at hI
  exact ⟨I, hI, Formula.mem_enclose (inBox_caseBox hx ha) c.f hI⟩

end Englib.Cert.VerifiedFormulaCases

namespace Englib.Cert.VerifiedFormulaCases

open CaseTable

variable (V : VerifiedFormulaCases)

/-- **Each formula stays within its claimed limits where its case applies.** -/
theorem limits {c : CaseV} (hc : c ∈ V.cases) {x : ℕ → ℝ} (hx : CaseTable.InBox V.box x)
    (ha : Applies c.cond x) : (∀ l ∈ c.low, (l : ℝ) ≤ c.f.eval x) ∧
      ∀ u ∈ c.high, c.f.eval x ≤ u := by
  have h := V.lim c hc
  unfold limitsOk at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    simp [h.1, h.2]
  · exact robustOk_holds h (inBox_caseBox hx ha)

end Englib.Cert.VerifiedFormulaCases

namespace Englib.Cert.VerifiedFormulaCases

open CaseTable

variable (V : VerifiedFormulaCases)

/-- **Each formula strictly increases (or decreases) with the input named**, along every
segment of its region on which only that input moves. -/
theorem strictMono {m : MonoV} (hm : m ∈ V.monotone) {i : ℕ} (hi : i ∈ m.sel) :
    ∃ c, V.cases[i]? = some c ∧ ∀ {x0 : ℕ → ℝ} {a b : ℝ}, (∀ t ∈ Set.Icc a b,
      Formula.InBox (caseBox V.box c.cond) (Function.update x0 m.k t)) →
    (if m.incr then StrictMonoOn (fun t => c.f.eval (Function.update x0 m.k t)) (Set.Icc a b)
     else StrictAntiOn (fun t => c.f.eval (Function.update x0 m.k t)) (Set.Icc a b)) := by
  obtain ⟨c, hci, h⟩ := V.mono m hm i hi
  refine ⟨c, hci, fun {x0 a b} hx => ?_⟩
  have hc : c ∈ V.cases := List.mem_of_getElem? hci
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 (V.defined c hc)
  rw [Formula.encloseQ_eq] at hI
  unfold monoOk at h
  split at h
  · rename_i J hJ
    rw [Formula.encloseQ_eq] at hJ
    cases hm' : m.incr <;> rw [hm'] at h <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact Formula.strictAntiOn_of_diff hx hI hJ (by simpa using h)
    · exact Formula.strictMonoOn_of_diff hx hI hJ (by simpa using h)
  · simp at h

end Englib.Cert.VerifiedFormulaCases

namespace Englib.Cert.VerifiedFormulaCases

open CaseTable

variable (V : VerifiedFormulaCases)

/-- **Where two cases meet, their formulas differ by at most the tolerance.** -/
theorem join {jn : JoinV} (hj : jn ∈ V.joins) :
    ∃ a b, V.cases[jn.i]? = some a ∧ V.cases[jn.j]? = some b ∧
      ∀ x, Formula.InBox (faceBox V.box a.cond b.cond jn.k jn.t) x →
        |a.f.eval x - b.f.eval x| ≤ jn.tol := by
  have h := V.join_ok jn hj
  unfold joinOk at h
  split at h
  · rename_i a b ha hb
    refine ⟨a, b, ha, hb, fun x hx => ?_⟩
    have := robustOk_holds h hx
    simp only [Option.mem_def, Option.some.injEq, forall_eq', Formula.eval] at this
    rw [abs_le]; push_cast at this; exact ⟨this.1, this.2⟩
  · simp at h

end Englib.Cert.VerifiedFormulaCases
