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
public import Mathlib.Tactic.Ring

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
* `Hierarchy.Design.constrained_parts`: with `constrainedOkB`, **every protected part holds
  whatever the fuses carry within their overstrength, among the forces that satisfy the linear
  constraints**; the multipliers (a dual solution of the linear program of the largest demand)
  are the proof.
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

/-! ### Linear constraints on the fuse forces -/

/-- The constraint holds for the fuse forces `x`: its value is within its limits. -/
def Constraint.Holds {f : Nat} (C : Constraint f) (x : Fin f → ℚ) : Prop :=
  (∀ l ∈ C.lo, l ≤ termsValue C.terms x) ∧ (∀ h ∈ C.hi, termsValue C.terms x ≤ h)

section Constraints

variable {f : Nat}

theorem termsValue_nil (x : Fin f → ℚ) : termsValue ([] : List (Fin f × ℚ)) x = 0 := rfl

theorem termsValue_cons (a : Fin f × ℚ) (l : List (Fin f × ℚ)) (x : Fin f → ℚ) :
    termsValue (a :: l) x = a.2 * x a.1 + termsValue l x := by
  simp [termsValue]

theorem termsValue_append (l l' : List (Fin f × ℚ)) (x : Fin f → ℚ) :
    termsValue (l ++ l') x = termsValue l x + termsValue l' x := by
  simp [termsValue]

/-- Merging adjacent terms of the same fuse keeps the value. -/
theorem termsValue_combine (l : List (Fin f × ℚ)) (x : Fin f → ℚ) :
    termsValue (combine l) x = termsValue l x := by
  induction l using combine.induct with
  | case1 a b t h ih =>
    rw [combine.eq_1]
    split
    · rw [ih, termsValue_cons, termsValue_cons, termsValue_cons, h]
      ring
    · contradiction
  | case2 a b t h ih =>
    rw [combine.eq_1]
    split
    · contradiction
    · rw [termsValue_cons, ih, termsValue_cons, termsValue_cons, termsValue_cons]
  | case3 l hl =>
    rw [combine.eq_def]
    split
    next a b t => exact (hl a b t rfl).elim
    next => rfl

/-- Reordering the terms keeps the value. -/
theorem termsValue_perm {l l' : List (Fin f × ℚ)} (h : l.Perm l') (x : Fin f → ℚ) :
    termsValue l x = termsValue l' x :=
  (h.map _).sum_eq

/-- The terms of a constraint times `-y` have `-y` times its value. -/
theorem termsValue_scaled (ts : List (Fin f × ℚ)) (y : ℚ) (x : Fin f → ℚ) :
    termsValue (ts.map fun t => (t.1, -(y * t.2))) x = -(y * termsValue ts x) := by
  induction ts with
  | nil => simp [termsValue]
  | cons a t ih =>
    simp only [List.map_cons, termsValue_cons, ih]
    ring

/-- **The demand splits into the constraints and what is left**: for any multipliers,
`∑ terms = ∑ y · (value of the constraint) + ∑ residual`. -/
theorem termsValue_split (cs : Array (Constraint f)) (ts : List (Fin f × ℚ))
    (ys : List (Nat × ℚ)) (x : Fin f → ℚ) :
    termsValue ts x = (ys.map fun m => m.2 * termsValue (cs.getD m.1 default).terms x).sum +
      termsValue (residual cs ts ys) x := by
  rw [residual, termsValue_combine, termsValue_perm (List.mergeSort_perm _ _),
    termsValue_append]
  suffices hs : ∀ ys : List (Nat × ℚ), termsValue (ys.flatMap fun m =>
      (cs.getD m.1 default).terms.map fun t => (t.1, -(m.2 * t.2))) x =
      -(ys.map fun m => m.2 * termsValue (cs.getD m.1 default).terms x).sum by
    rw [hs]; ring
  intro ys
  induction ys with
  | nil => simp [termsValue]
  | cons m t ih =>
    rw [List.flatMap_cons, termsValue_append, ih, termsValue_scaled, List.map_cons,
      List.sum_cons]
    ring

/-- A constraint of the array, or the default one (no terms, no limits), holds when all hold. -/
theorem holds_getD {cs : Array (Constraint f)} {x : Fin f → ℚ}
    (hc : ∀ C ∈ cs.toList, C.Holds x) (j : Nat) : (cs.getD j default).Holds x := by
  unfold Array.getD
  split
  · exact hc _ (Array.getElem_mem_toList _)
  · exact ⟨fun l hl => by simp [default] at hl, fun h hh => by simp [default] at hh⟩

/-- `y` times the value of a constraint that holds is at most `yUpper`. -/
theorem le_yUpper {C : Constraint f} {x : Fin f → ℚ} (hC : C.Holds x) {y b : ℚ}
    (h : C.yUpper y = some b) : y * termsValue C.terms x ≤ b := by
  unfold Constraint.yUpper at h
  split_ifs at h with h0 hp
  · cases h; simp [h0]
  · cases hh : C.hi with
    | none => simp [hh] at h
    | some u =>
      simp only [hh, Option.map_some, Option.some.injEq] at h
      subst h
      exact mul_le_mul_of_nonneg_left (hC.2 u hh) hp.le
  · cases hl : C.lo with
    | none => simp [hl] at h
    | some l =>
      simp only [hl, Option.map_some, Option.some.injEq] at h
      subst h
      exact mul_le_mul_of_nonpos_left (hC.1 l hl) (le_of_lt (lt_of_le_of_ne (not_lt.mp hp) h0))

/-- `y` times the value of a constraint that holds is at least `yLower`. -/
theorem yLower_le {C : Constraint f} {x : Fin f → ℚ} (hC : C.Holds x) {y b : ℚ}
    (h : C.yLower y = some b) : b ≤ y * termsValue C.terms x := by
  unfold Constraint.yLower at h
  split_ifs at h with h0 hp
  · cases h; simp [h0]
  · cases hl : C.lo with
    | none => simp [hl] at h
    | some l =>
      simp only [hl, Option.map_some, Option.some.injEq] at h
      subst h
      exact mul_le_mul_of_nonneg_left (hC.1 l hl) hp.le
  · cases hh : C.hi with
    | none => simp [hh] at h
    | some u =>
      simp only [hh, Option.map_some, Option.some.injEq] at h
      subst h
      exact mul_le_mul_of_nonpos_left (hC.2 u hh) (le_of_lt (lt_of_le_of_ne (not_lt.mp hp) h0))

/-- A sum of terms each at most its optional bound is at most the sum of the bounds. -/
theorem sum_le_sumSome {α : Type} (g : α → ℚ) (o : α → Option ℚ)
    (hle : ∀ a b, o a = some b → g a ≤ b) :
    ∀ (l : List α) (s : ℚ), sumSome (l.map o) = some s → (l.map g).sum ≤ s
  | [], s, h => by simp only [List.map_nil, sumSome, Option.some.injEq] at h; simp [← h]
  | a :: t, s, h => by
    simp only [List.map_cons, sumSome] at h
    split at h
    · rename_i b c hb hc
      simp only [Option.some.injEq] at h
      rw [List.map_cons, List.sum_cons, ← h]
      exact add_le_add (hle a b hb) (sum_le_sumSome g o hle t c hc)
    · simp at h

/-- A sum of terms each at least its optional bound is at least the sum of the bounds. -/
theorem sumSome_le_sum {α : Type} (g : α → ℚ) (o : α → Option ℚ)
    (hle : ∀ a b, o a = some b → b ≤ g a) :
    ∀ (l : List α) (s : ℚ), sumSome (l.map o) = some s → s ≤ (l.map g).sum
  | [], s, h => by simp only [List.map_nil, sumSome, Option.some.injEq] at h; simp [← h]
  | a :: t, s, h => by
    simp only [List.map_cons, sumSome] at h
    split at h
    · rename_i b c hb hc
      simp only [Option.some.injEq] at h
      rw [List.map_cons, List.sum_cons, ← h]
      exact add_le_add (hle a b hb) (sumSome_le_sum g o hle t c hc)
    · simp at h

/-- Every element of a list has a partner in its zip with a list of the same length. -/
theorem exists_mem_zip {α β : Type} {l : List α} {l' : List β} (hl : l'.length = l.length)
    {a : α} (ha : a ∈ l) : ∃ b, (a, b) ∈ l.zip l' := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  exact ⟨l'[i]'(hl ▸ hi), List.mem_iff_getElem.mpr
    ⟨i, by simp [List.length_zip, hl, hi], by simp⟩⟩

namespace Design

variable (D : Design f)

/-- The value of the terms is at most `boxUpper` with the fuses within their overstrength. -/
theorem le_boxUpper {x : Fin f → ℚ} (hx : D.Within x) (ts : List (Fin f × ℚ)) :
    termsValue ts x ≤ D.boxUpper ts :=
  List.sum_le_sum fun t _ => D.term_le hx t

/-- The value of the terms is at least `boxLower` with the fuses within their overstrength. -/
theorem boxLower_le {x : Fin f → ℚ} (hx : D.Within x) (ts : List (Fin f × ℚ)) :
    D.boxLower ts ≤ termsValue ts x :=
  List.sum_le_sum fun t _ => D.le_term hx t

/-- `cUpper` bounds the demand from above, for fuse forces within the overstrength that satisfy
the constraints. -/
theorem demand_le_cUpper {cs : Array (Constraint f)} {x : Fin f → ℚ} (hx : D.Within x)
    (hc : ∀ C ∈ cs.toList, C.Holds x) {P : Part f} {ys : List (Nat × ℚ)} {u : ℚ}
    (h : D.cUpper cs P ys = some u) : P.demand x ≤ u := by
  unfold cUpper at h
  cases hs : sumSome (ys.map fun m => (cs.getD m.1 default).yUpper m.2) with
  | none => rw [hs] at h; simp at h
  | some s =>
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    have h1 : (ys.map fun m => m.2 * termsValue (cs.getD m.1 default).terms x).sum ≤ s :=
      sum_le_sumSome _ _ (fun m b hb => le_yUpper (holds_getD hc m.1) hb) ys s hs
    have h2 := D.le_boxUpper hx (residual cs P.terms ys)
    have h3 := termsValue_split cs P.terms ys x
    have h4 : P.demand x = P.other + termsValue P.terms x := rfl
    linarith

/-- `cLower` bounds the demand from below, for the same forces. -/
theorem cLower_le_demand {cs : Array (Constraint f)} {x : Fin f → ℚ} (hx : D.Within x)
    (hc : ∀ C ∈ cs.toList, C.Holds x) {P : Part f} {ys : List (Nat × ℚ)} {w : ℚ}
    (h : D.cLower cs P ys = some w) : w ≤ P.demand x := by
  unfold cLower at h
  cases hs : sumSome (ys.map fun m => (cs.getD m.1 default).yLower m.2) with
  | none => rw [hs] at h; simp at h
  | some s =>
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    have h1 : s ≤ (ys.map fun (m : ℕ × ℚ) =>
        m.2 * termsValue (cs.getD m.1 default).terms x).sum :=
      sumSome_le_sum (α := ℕ × ℚ) _ _ (fun m b hb => yLower_le (holds_getD hc m.1) hb) ys s hs
    have h2 := D.boxLower_le hx (residual cs P.terms ys)
    have h3 := termsValue_split cs P.terms ys x
    have h4 : P.demand x = P.other + termsValue P.terms x := rfl
    linarith

/-- **With constraints, every protected part holds whatever the fuses carry within their
overstrength, among the forces that satisfy every constraint**, when `constrainedOkB` passes.
The constraints are assumptions: forces that break one are not covered. -/
theorem constrained_parts {cs : Array (Constraint f)} {ms : List Mult}
    (h : D.constrainedOkB cs ms = true) {x : Fin f → ℚ} (hx : D.Within x)
    (hc : ∀ C ∈ cs.toList, C.Holds x) : ∀ P ∈ D.parts, P.Holds x := by
  simp only [constrainedOkB, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨-, hlen⟩, hall⟩ := h
  intro P hP
  obtain ⟨m, hm⟩ := exists_mem_zip hlen hP
  have hpm := hall _ hm
  simp only [multOkB, Bool.and_eq_true] at hpm
  obtain ⟨hu, hl⟩ := hpm
  refine ⟨fun l hl' => ?_, ?_⟩
  · simp only [Option.mem_def] at hl'
    rw [hl'] at hl
    simp only at hl
    split at hl
    · rename_i w hw
      exact le_trans (of_decide_eq_true hl) (D.cLower_le_demand hx hc hw)
    · simp at hl
  · split at hu
    · rename_i u hu'
      exact le_trans (D.demand_le_cUpper hx hc hu') (of_decide_eq_true hu)
    · simp at hu

end Design

end Constraints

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
