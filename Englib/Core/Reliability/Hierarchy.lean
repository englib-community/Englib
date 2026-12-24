/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Reliability.Hierarchy.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith

/-!
# Capacity design: a hierarchy of strengths

Capacity design chooses which part of a system gives way first, and makes everything else strong
enough for what that part can deliver. In a frame, beam ends form plastic hinges and the shear
of the beams, the columns, the joints and the foundations are made stronger than the forces the
hinges can carry; in a braced frame, the braces yield and their connections must not break; in a
bolted joint, the plate yields before the bolts shear; in an electrical installation, the fuse
nearest a fault blows before those upstream; a shear pin breaks before the gearbox.

Here a **fuse** carries a force between its strengths, raised by an overstrength factor (the
spread of material strength and hardening); a **protected part** has a demand that is linear in
the fuse forces (from the equilibrium of a free body or a code's formula), plus actions the fuses
do not limit, and strengths it must stay within. The check takes, for each part, the worst
combination of fuse forces, each at either end of its range.

## Main definitions

* `Hierarchy.Fuse`, `Hierarchy.Part`, `Hierarchy.Design`; `Design.Within`: fuse forces within
  the overstrength (in `Defs`).
* `Design.upper`, `Design.lower`: the extreme demands on a part; the check `Design.okB` (in
  `Defs`).

## Main statements

* `Hierarchy.Design.within_parts`: **if the check passes, every protected part holds whatever
  the fuses carry, up to their overstrength**: whichever way the fuses share the load, none of
  them can deliver enough to fail a protected part.
* `Hierarchy.Design.fuses_reach`: the fuses can all reach their strength at once with every
  protected part holding, so the fuses, not the protected parts, limit the system.
* `Hierarchy.Design.exists_fails`: **the check is exact**: when a part is refused, some fuse
  forces within the overstrength fail it.
* `Hierarchy.Design.states_hold`: with `statesOkB`, every listed state is within the
  overstrength and every protected part holds at each of them (a weaker claim, for the states
  of an intended mechanism).
* `Hierarchy.AmpGroup.okB_holds`: in an amplified group, `Ω` is the smallest ratio
  `(R − F0) / F` over the fuses with `F > 0` (`omegaOf_le`, `omegaOf_attained`), and every
  protected part holds `base + min(k · max(Ω, Ω_min), cap) · load`.

## Implementation notes

A claim about the free bodies, factors and strengths given: which free bodies and factors a
design must use (the overstrength factor, a resistance factor, the ratio of column to beam
strength) is the code's, cited by issuer, edition and clause; that the overstrength factor covers
the real strength of the fuses is evidence. That the real system forms the intended mechanism
(higher modes, strain hardening, the loading path, dynamics) is not proved here. The terms of a
part list its fuses in increasing order, each once, so that the check is exact. A part with no
limit the other way (`lo = none`) is one side of an interaction domain: a column's axial force
and moment, both linear in the fuse forces, within a polygon given by its sides (each side a
part with demand `a N + b M` and strength `c`).

## Tags

capacity design, strength hierarchy, overstrength, ductility, fuse, selectivity, plastic hinge

## Summary

- Contents: capacity design, a hierarchy of strengths: fuses with an overstrength, and the parts
  they protect
- Results: a checked design **keeps every protected part within its strength whatever the fuses
  carry up to their overstrength**; the fuses can all reach their strength first
-/

@[expose] public section

namespace Englib

namespace Hierarchy

namespace Design

variable {f : Nat} (D : Design f)

/-- One term is at most its largest value over the fuse's range. -/
theorem term_le {x : Fin f → ℚ} (hx : D.Within x) (t : Fin f × ℚ) :
    t.2 * x t.1 ≤
      if 0 ≤ t.2 then t.2 * (D.fuses t.1).top else t.2 * (D.fuses t.1).bot := by
  obtain ⟨hb, ht⟩ := hx t.1
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left ht h
  · exact mul_le_mul_of_nonpos_left hb (le_of_lt (not_le.mp h))

/-- One term is at least its smallest value over the fuse's range. -/
theorem le_term {x : Fin f → ℚ} (hx : D.Within x) (t : Fin f × ℚ) :
    (if 0 ≤ t.2 then t.2 * (D.fuses t.1).bot else t.2 * (D.fuses t.1).top) ≤
      t.2 * x t.1 := by
  obtain ⟨hb, ht⟩ := hx t.1
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left hb h
  · exact mul_le_mul_of_nonpos_left ht (le_of_lt (not_le.mp h))

/-- **The demand on a part lies between `lower` and `upper`** whenever the fuses are within
their overstrength. -/
theorem demand_mem {x : Fin f → ℚ} (hx : D.Within x) (P : Part f) :
    D.lower P ≤ P.demand x ∧ P.demand x ≤ D.upper P := by
  refine ⟨add_le_add_right (List.sum_le_sum fun t _ => ?_) _,
    add_le_add_right (List.sum_le_sum fun t _ => ?_) _⟩
  · exact D.le_term hx t
  · exact D.term_le hx t

/-- The part holds for the fuse forces `x`: its demand is at most `hi` and at least `lo` (if
there is one). -/
def _root_.Englib.Hierarchy.Part.Holds (P : Part f) (x : Fin f → ℚ) : Prop :=
  (∀ l ∈ P.lo, l ≤ P.demand x) ∧ P.demand x ≤ P.hi

/-- `aboveB` means: at least the limit, if there is one. -/
theorem aboveB_iff (lo : Option ℚ) (v : ℚ) : aboveB lo v = true ↔ ∀ l ∈ lo, l ≤ v := by
  cases lo <;> simp [aboveB]

/-- **Every protected part holds whatever the fuses carry, up to their overstrength**, when the
check passes. -/
theorem within_parts (h : D.okB = true) {x : Fin f → ℚ} (hx : D.Within x) :
    ∀ P ∈ D.parts, P.Holds x := by
  simp only [okB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  intro P hP
  obtain ⟨-, hl, hu⟩ := h.2 P hP
  obtain ⟨h1, h2⟩ := D.demand_mem hx P
  rw [aboveB_iff] at hl
  exact ⟨fun l hl' => le_trans (hl l hl') h1, le_trans h2 hu⟩

/-- The fuses are well formed when the check passes. -/
theorem wellFormed (h : D.okB = true) (k : Fin f) : (D.fuses k).WellFormed := by
  simp only [okB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at h
  exact h.1 k

/-- A well-formed fuse's range is not empty: `over · lo ≤ 0 ≤ over · hi`. -/
theorem bot_le_top {u : Fuse} (hu : u.WellFormed) : u.bot ≤ 0 ∧ 0 ≤ u.top := by
  obtain ⟨hlo, hhi, hov⟩ := hu
  simp only [Fuse.top, Fuse.bot]
  constructor <;> nlinarith

/-- **The fuses can all reach their strength first**: with every fuse at its strength `hi`
(or any forces between its strengths `lo` and `hi`), the forces are within the overstrength, so
every protected part holds. -/
theorem fuses_reach (h : D.okB = true) {x : Fin f → ℚ}
    (hx : ∀ k, (D.fuses k).lo ≤ x k ∧ x k ≤ (D.fuses k).hi) :
    ∀ P ∈ D.parts, P.Holds x := by
  refine D.within_parts h fun k => ?_
  obtain ⟨hlo, hhi, hov⟩ := D.wellFormed h k
  obtain ⟨h1, h2⟩ := hx k
  simp only [Fuse.top, Fuse.bot]
  constructor
  · nlinarith
  · nlinarith

/-! ### The check is exact -/

/-- In increasing terms, every later fuse comes after the first. -/
theorem increasingB_lt {a : Fin f × ℚ} :
    ∀ {L : List (Fin f × ℚ)}, increasingB (a :: L) = true → ∀ t ∈ L, a.1 < t.1
  | [], _, t, ht => by simp at ht
  | b :: L, h, t, ht => by
    simp only [increasingB, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h.1
    · exact Fin.lt_trans h.1 (increasingB_lt h.2 t ht)

/-- The rest of increasing terms is increasing. -/
theorem increasingB_tail {a : Fin f × ℚ} {L : List (Fin f × ℚ)}
    (h : increasingB (a :: L) = true) : increasingB L = true := by
  cases L with
  | nil => rfl
  | cons b L =>
    simp only [increasingB, Bool.and_eq_true] at h
    exact h.2

/-- In increasing terms, looking up the fuse of a term finds that term. -/
theorem find_of_mem : ∀ {L : List (Fin f × ℚ)}, increasingB L = true →
    ∀ t ∈ L, L.find? (fun s => s.1 == t.1) = some t
  | [], _, t, ht => by simp at ht
  | a :: L, h, t, ht => by
    rcases List.mem_cons.1 ht with rfl | ht'
    · simp
    · have hlt := increasingB_lt h t ht'
      have hne : (a.1 == t.1) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun e => by rw [e] at hlt; exact Fin.lt_irrefl _ hlt
      rw [List.find?_cons, hne]
      exact find_of_mem (increasingB_tail h) t ht'

/-- The fuse forces at which the demand on `P` is largest (`up`) or smallest (`!up`): each fuse
of the part at the end of its range that pushes the demand that way; the others at `bot`. -/
def extreme (P : Part f) (up : Bool) (k : Fin f) : ℚ :=
  match P.terms.find? (fun s => s.1 == k) with
  | some t => if (0 ≤ t.2) = up then (D.fuses k).top else (D.fuses k).bot
  | none => (D.fuses k).bot

/-- The extreme forces are within the overstrength. -/
theorem extreme_within (hw : ∀ k, (D.fuses k).WellFormed) (P : Part f) (up : Bool) :
    D.Within (D.extreme P up) := by
  intro k
  obtain ⟨h1, h2⟩ := bot_le_top (hw k)
  unfold extreme
  split
  · split_ifs <;> constructor <;> linarith
  · constructor <;> linarith

/-- **The largest demand is reached**: at the extreme forces, the demand is `upper`. -/
theorem demand_extreme_up {P : Part f} (hs : increasingB P.terms = true) :
    P.demand (D.extreme P true) = D.upper P := by
  unfold Part.demand upper
  congr 1
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  simp only [extreme, find_of_mem hs t ht]
  by_cases h0 : 0 ≤ t.2 <;> simp [h0]

/-- **The smallest demand is reached**: at the extreme forces, the demand is `lower`. -/
theorem demand_extreme_down {P : Part f} (hs : increasingB P.terms = true) :
    P.demand (D.extreme P false) = D.lower P := by
  unfold Part.demand lower
  congr 1
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  simp only [extreme, find_of_mem hs t ht]
  by_cases h0 : 0 ≤ t.2 <;> simp [h0]

/-- **The check is exact**: if the fuses are well formed and a part's terms are increasing but
the part does not pass, some fuse forces within the overstrength fail it. So a refused design
can really fail a protected part, not only in the check. -/
theorem exists_fails (hw : ∀ k, (D.fuses k).WellFormed) {P : Part f}
    (hs : increasingB P.terms = true) (hP : ¬ D.PartOKQ P) :
    ∃ x, D.Within x ∧ ¬ P.Holds x := by
  unfold PartOKQ at hP
  rw [aboveB_iff] at hP
  by_cases hu : D.upper P ≤ P.hi
  · refine ⟨D.extreme P false, D.extreme_within hw P false, fun hh => hP ⟨?_, hu⟩⟩
    rw [← D.demand_extreme_down hs]
    exact hh.1
  · refine ⟨D.extreme P true, D.extreme_within hw P true, fun hh => hu ?_⟩
    rw [← D.demand_extreme_up hs]
    exact hh.2

/-- **At every listed state, the fuses are within their overstrength and every protected part
holds**, when `statesOkB` passes. -/
theorem states_hold {xs : List (Fin f → ℚ)} (h : D.statesOkB xs = true) :
    ∀ x ∈ xs, D.Within x ∧ ∀ P ∈ D.parts, P.Holds x := by
  simp only [statesOkB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_finRange, true_implies] at h
  intro x hx
  obtain ⟨hw, hp⟩ := h.2 x hx
  refine ⟨fun k => hw k, fun P hP => ?_⟩
  obtain ⟨hl, hu⟩ := hp P hP
  rw [aboveB_iff] at hl
  exact ⟨hl, hu⟩

end Design

/-- `Ω` is at most the ratio of every fuse with `F > 0`. -/
theorem omegaOf_le : ∀ {L : List AmpFuse} {w : ℚ}, omegaOf L = some w →
    ∀ u ∈ L, 0 < u.F → w ≤ u.ratio
  | [], _, h => by simp [omegaOf] at h
  | v :: t, w, h => by
    intro u hu hF
    unfold omegaOf at h
    by_cases hv : 0 < v.F
    · simp only [hv, ↓reduceIte, Option.some.injEq] at h
      cases ht : omegaOf t with
      | none =>
        rw [ht] at h
        rcases List.mem_cons.1 hu with rfl | hu
        · exact h.symm.le
        · -- no fuse of `t` has `F > 0`
          exfalso
          have : ∀ {L : List AmpFuse}, omegaOf L = none → ∀ u ∈ L, ¬ 0 < u.F := by
            intro L
            induction L with
            | nil => simp
            | cons a r ih =>
              intro hL u hu
              unfold omegaOf at hL
              by_cases ha : 0 < a.F
              · simp [ha] at hL
              · simp only [ha, ↓reduceIte] at hL
                rcases List.mem_cons.1 hu with rfl | hu
                · exact ha
                · exact ih hL u hu
          exact this ht u hu hF
      | some w' =>
        rw [ht] at h
        rcases List.mem_cons.1 hu with rfl | hu
        · rw [← h]; exact min_le_left _ _
        · rw [← h]; exact (min_le_right _ _).trans (omegaOf_le ht u hu hF)
    · simp only [hv, ↓reduceIte] at h
      rcases List.mem_cons.1 hu with rfl | hu
      · exact absurd hF hv
      · exact omegaOf_le h u hu hF

/-- `Ω` is the ratio of some fuse with `F > 0`. -/
theorem omegaOf_attained : ∀ {L : List AmpFuse} {w : ℚ}, omegaOf L = some w →
    ∃ u ∈ L, 0 < u.F ∧ u.ratio = w
  | [], _, h => by simp [omegaOf] at h
  | v :: t, w, h => by
    unfold omegaOf at h
    by_cases hv : 0 < v.F
    · simp only [hv, ↓reduceIte, Option.some.injEq] at h
      cases ht : omegaOf t with
      | none => rw [ht] at h; exact ⟨v, List.mem_cons_self .., hv, h⟩
      | some w' =>
        rw [ht] at h
        rcases min_choice v.ratio w' with hm | hm
        · exact ⟨v, List.mem_cons_self .., hv, hm ▸ h⟩
        · obtain ⟨u, hu, hF, hr⟩ := omegaOf_attained ht
          exact ⟨u, List.mem_cons_of_mem _ hu, hF, hr.trans (hm ▸ h)⟩
    · simp only [hv, ↓reduceIte] at h
      obtain ⟨u, hu, hF, hr⟩ := omegaOf_attained h
      exact ⟨u, List.mem_cons_of_mem _ hu, hF, hr⟩

/-- **The check of an amplified group**: some fuse has `F > 0`, so `Ω` is defined, and every
protected part holds its amplified demand `base + min(factor · max(Ω, Ω_min), cap) · load`. -/
theorem AmpGroup.okB_holds {G : AmpGroup} (h : G.okB = true) :
    ∃ w, G.omegaUsed = some w ∧ ∀ P ∈ G.parts,
      (∀ l ∈ P.lo, l ≤ G.demand w P) ∧ G.demand w P ≤ P.hi := by
  unfold AmpGroup.okB at h
  cases hw : G.omegaUsed with
  | none => rw [hw] at h; exact absurd h Bool.false_ne_true
  | some w =>
    rw [hw] at h
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨w, rfl, fun P hP => ?_⟩
    obtain ⟨hl, hu⟩ := h P hP
    rw [Design.aboveB_iff] at hl
    exact ⟨hl, hu⟩

end Hierarchy

end Englib
