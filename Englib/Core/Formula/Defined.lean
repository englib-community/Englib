/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Formula.Pin

/-!
# Where a formula is defined

`Formula.eval` gives a real number to every formula, also where an engineer would say that there
is none: in Lean `1 / 0 = 0`, `√(−1) = 0` and `log (−1) = 0`, and a table read outside its points
follows its last piece. `Formula.Defined x f` says that nothing of the kind happens at the inputs
`x`: no divisor is 0, no square root is taken of a negative number, no logarithm of a number that
is not above 0, no arcsine outside `[−1, 1]`, and no table is read outside its points.

The checks of `Englib.Core.Formula.MeanValue` and `Englib.Core.Formula.Pin` pass only if the
formula is defined at **every** real point of the box, also when they cut the box into pieces or
look at one end of a range only. So a claim that they prove is never about such a made-up value.

## Main definitions

* `Formula.Defined x f`: every operation of `f` has its usual meaning at the inputs `x`.

## Main statements

* `Formula.defined_of_enclose`: **where the range of `f` on a box exists, `f` is defined on the
  whole box**.
* `Formula.defined_of_checkSplitMV`, `Formula.defined_of_checkPinned`: **if the check passes, `f`
  is defined on the whole box**.

## Tags

partial function, division by zero, domain, interval arithmetic

## Summary

- Contents: where every operation of a formula is defined
- Results: **a check that passes shows that the formula is defined at every point of the box**
-/

@[expose] public section

namespace Englib

namespace Formula

/-- The number `y` lies between the first and the last of the numbers `xs` (at least one). -/
def Spans (xs : List ℚ) (y : ℝ) : Prop :=
  xs ≠ [] ∧ (∀ p ∈ xs.head?, (p : ℝ) ≤ y) ∧ ∀ q ∈ xs.getLast?, y ≤ (q : ℝ)

/-- Every operation of the formula has its usual meaning at the inputs `x`: no divisor is 0, no
square root of a negative number, no logarithm of a number that is not above 0, no arcsine outside
`[−1, 1]`, and no table read outside its points. It does not say that the inputs exist (an input
that a certificate does not list is refused by the checker). -/
def Defined (x : ℕ → ℝ) : Formula → Prop
  | var _ | const _ | pi => True
  | add a b | sub a b | mul a b | minOf a b | maxOf a b => Defined x a ∧ Defined x b
  | neg a | pow a _ | exp a | sin a | cos a | atan a | absOf a => Defined x a
  | div a b => Defined x a ∧ Defined x b ∧ eval x b ≠ 0
  | sqrt a => Defined x a ∧ 0 ≤ eval x a
  | log a => Defined x a ∧ 0 < eval x a
  | asin a => Defined x a ∧ -1 ≤ eval x a ∧ eval x a ≤ 1
  | table a pts => Defined x a ∧ Spans (pts.map Prod.fst) (eval x a)
  | table2 a b rows => Defined x a ∧ Defined x b ∧ Spans (rows.map Prod.fst) (eval x b) ∧
      ∀ r ∈ rows, Spans (r.2.map Prod.fst) (eval x a)
  | curve a pts => Defined x a ∧ Spans (pts.map Prod.fst) (eval x a)
  | curve2 a b rows => Defined x a ∧ Defined x b ∧ Spans (rows.map Prod.fst) (eval x b) ∧
      ∀ r ∈ rows, Spans (r.2.1.map Prod.fst) (eval x a) ∧ Spans (r.2.2.map Prod.fst) (eval x a)

/-! ### From the tests of the checker -/

lemma spans_of_ends {α : Type} {l : List (ℚ × α)} {I : Interval ℚ} {y : ℝ}
    (hy : Interval.Mem y (toR I)) (h1 : ∃ p, l.head? = some p ∧ p.1 ≤ I.lo)
    (h2 : ∃ q, l.getLast? = some q ∧ I.hi ≤ q.1) : Spans (l.map Prod.fst) y := by
  obtain ⟨p, hp, hp'⟩ := h1
  obtain ⟨q, hq, hq'⟩ := h2
  refine ⟨fun e => by simp [List.map_eq_nil_iff.1 e] at hp, fun r hr => ?_, fun r hr => ?_⟩
  · simp only [List.head?_map, hp, Option.map_some, Option.mem_def, Option.some.injEq] at hr
    subst hr
    exact le_trans (by simp only [toR]; exact_mod_cast hp') hy.1
  · simp only [List.getLast?_map, hq, Option.map_some, Option.mem_def, Option.some.injEq] at hr
    subst hr
    exact hy.2.trans (by simp only [toR]; exact_mod_cast hq')

lemma spans_of_table {pts : List (ℚ × ℚ)} {I : Interval ℚ} {y : ℝ}
    (hy : Interval.Mem y (toR I)) (h : Table.covers pts I.lo I.hi = true) :
    Spans (pts.map Prod.fst) y := by
  unfold Table.covers at h
  cases h1 : pts.head? <;> cases h2 : pts.getLast? <;> rw [h1, h2] at h <;>
    simp only [Bool.false_eq_true, decide_eq_true_eq] at h
  exact spans_of_ends hy ⟨_, h1, h.1⟩ ⟨_, h2, h.2⟩

lemma spans_of_curve {pts : List Curve.Pt} {I : Interval ℚ} {y : ℝ}
    (hy : Interval.Mem y (toR I)) (h : Curve.covers pts I.lo I.hi = true) :
    Spans (pts.map Prod.fst) y := by
  unfold Curve.covers at h
  cases h1 : pts.head? <;> cases h2 : pts.getLast? <;> rw [h1, h2] at h <;>
    simp only [Bool.false_eq_true, decide_eq_true_eq] at h
  exact spans_of_ends hy ⟨_, h1, h.1⟩ ⟨_, h2, h.2⟩

lemma spans_of_table2 {rows : List (ℚ × List (ℚ × ℚ))} {I J : Interval ℚ} {u v : ℝ}
    (hu : Interval.Mem u (toR I)) (hv : Interval.Mem v (toR J))
    (h : Table2.covers rows I.lo I.hi J.lo J.hi = true) :
    Spans (rows.map Prod.fst) v ∧ ∀ r ∈ rows, Spans (r.2.map Prod.fst) u := by
  simp only [Table2.covers, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨?_, fun r hr => spans_of_table hu (h.2 r hr)⟩
  simpa [List.map_map, Function.comp_def] using spans_of_table hv h.1

lemma spans_of_curve2 {rows : Curve2.Rows} {I J : Interval ℚ} {u v : ℝ}
    (hu : Interval.Mem u (toR I)) (hv : Interval.Mem v (toR J))
    (h : Curve2.covers rows I.lo I.hi J.lo J.hi = true) :
    Spans (rows.map Prod.fst) v ∧
      ∀ r ∈ rows, Spans (r.2.1.map Prod.fst) u ∧ Spans (r.2.2.map Prod.fst) u := by
  simp only [Curve2.covers, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨-, h1⟩, h2⟩, h3⟩ := h
  refine ⟨?_, fun r hr => ⟨spans_of_curve hu (h3 r hr).1, spans_of_curve hu (h3 r hr).2⟩⟩
  cases e1 : rows.head? <;> cases e2 : rows.getLast? <;> rw [e1] at h1 <;> rw [e2] at h2 <;>
    simp only [Bool.false_eq_true, decide_eq_true_eq] at h1 h2
  exact spans_of_ends hv ⟨_, e1, h1⟩ ⟨_, e2, h2⟩

lemma nonneg_of_sqrtI {I K : Interval ℚ} (h : sqrtI I = some K) {y : ℝ}
    (hy : Interval.Mem y (toR I)) : 0 ≤ y := by
  unfold sqrtI at h
  split_ifs at h with hc
  exact le_trans (by simp only [toR]; exact_mod_cast hc.1) hy.1

/-- **Where the range of `f` on a box exists, `f` is defined on the whole box.** -/
theorem defined_of_enclose {box : Array (Interval ℚ)} {x : ℕ → ℝ} (hx : InBox box x) :
    ∀ (f : Formula) {I : Interval ℚ}, enclose box f = some I → Defined x f
  | var _, _, _ | const _, _, _ | pi, _, _ => trivial
  | add a b, I, h | sub a b, I, h | mul a b, I, h | minOf a b, I, h | maxOf a b, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> cases hb : enclose box b <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq] at h
    exact ⟨defined_of_enclose hx a ha, defined_of_enclose hx b hb⟩
  | neg a, I, h | pow a _, I, h | exp a, I, h | sin a, I, h | cos a, I, h | atan a, I, h
  | absOf a, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq] at h
    exact defined_of_enclose hx a ha
  | div a b, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> cases hb : enclose box b <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq] at h
    exact ⟨defined_of_enclose hx a ha, defined_of_enclose hx b hb,
      divI_ne_zero h (mem_enclose hx b hb)⟩
  | sqrt a, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq] at h
    exact ⟨defined_of_enclose hx a ha, nonneg_of_sqrtI h (mem_enclose hx a ha)⟩
  | log a, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq] at h
    exact ⟨defined_of_enclose hx a ha, logI_pos h (mem_enclose hx a ha)⟩
  | asin a, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq] at h
    have hr := asinI_range h
    have hm := mem_enclose hx a ha
    exact ⟨defined_of_enclose hx a ha,
      le_trans (by simp only [toR]; exact_mod_cast hr.1) hm.1,
      hm.2.trans (by simp only [toR]; exact_mod_cast hr.2)⟩
  | table a pts, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq] at h
    unfold tableI at h
    split_ifs at h with hc
    exact ⟨defined_of_enclose hx a ha, spans_of_table (mem_enclose hx a ha) hc.2⟩
  | curve a pts, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> rw [ha] at h <;> simp only [reduceCtorEq] at h
    unfold curveI at h
    split_ifs at h with hc
    exact ⟨defined_of_enclose hx a ha, spans_of_curve (mem_enclose hx a ha) hc.2⟩
  | table2 a b rows, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> cases hb : enclose box b <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq] at h
    unfold table2I at h
    split_ifs at h with hc
    exact ⟨defined_of_enclose hx a ha, defined_of_enclose hx b hb,
      spans_of_table2 (mem_enclose hx a ha) (mem_enclose hx b hb) hc.2⟩
  | curve2 a b rows, I, h => by
    simp only [enclose] at h
    cases ha : enclose box a <;> cases hb : enclose box b <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq] at h
    unfold curve2I at h
    split_ifs at h with hc
    exact ⟨defined_of_enclose hx a ha, defined_of_enclose hx b hb,
      spans_of_curve2 (mem_enclose hx a ha) (mem_enclose hx b hb) hc.2⟩

/-- **Where the slope range of `f` on a box exists, and `f` is defined at one point `x0` of the box,
`f` is defined on the whole box.** (One point is needed for a logarithm only: the slope range of
`log a` exists for a negative `a` too.) -/
theorem defined_of_slope {box : Array (Interval ℚ)} {x0 x : ℕ → ℝ} {k : ℕ}
    (hx0 : InBox box x0) (hx : InBox box x) :
    ∀ (f : Formula) {S : Interval ℚ}, slope box k f = some S → Defined x0 f → Defined x f
  | var _, _, _, _ | const _, _, _, _ | pi, _, _, _ => trivial
  | add a b, S, h, hd | sub a b, S, h, hd => by
    simp only [slope] at h
    cases ha : slope box k a <;> cases hb : slope box k b <;> rw [ha, hb] at h <;>
      simp only [reduceCtorEq] at h
    exact ⟨defined_of_slope hx0 hx a ha hd.1, defined_of_slope hx0 hx b hb hd.2⟩
  | neg a, S, h, hd => by
    simp only [slope] at h
    cases ha : slope box k a <;> rw [ha] at h <;> simp only [reduceCtorEq] at h
    exact defined_of_slope hx0 hx a ha hd
  | mul a b, S, h, _ | minOf a b, S, h, _ | maxOf a b, S, h, _ => by
    simp only [slope] at h
    cases ha : slope box k a <;> cases hb : slope box k b <;> cases hA : enclose box a <;>
      cases hB : enclose box b <;> rw [ha, hb, hA, hB] at h <;> simp only [reduceCtorEq] at h
    exact ⟨defined_of_enclose hx a hA, defined_of_enclose hx b hB⟩
  | pow a _, S, h, _ | exp a, S, h, _ | sin a, S, h, _ | cos a, S, h, _ | atan a, S, h, _
  | absOf a, S, h, _ => by
    simp only [slope] at h
    cases ha : slope box k a <;> cases hA : enclose box a <;> rw [ha, hA] at h <;>
      simp only [reduceCtorEq] at h
    exact defined_of_enclose hx a hA
  | div a b, S, h, _ => by
    simp only [slope] at h
    cases ha : slope box k a <;> cases hb : slope box k b <;> cases hA : enclose box a <;>
      cases hB : enclose box b <;> rw [ha, hb, hA, hB] at h <;> simp only [reduceCtorEq] at h
    have hm := mem_enclose hx b hB
    refine ⟨defined_of_enclose hx a hA, defined_of_enclose hx b hB, fun e => ?_⟩
    exact divI_ne_zero h (y := eval x b * eval x b)
      (by rw [toR_mul]; exact Interval.mem_mul hm hm) (by rw [e, mul_zero])
  | sqrt a, S, h, _ => by
    simp only [slope] at h
    cases ha : slope box k a <;> cases hA : enclose box a <;> rw [ha, hA] at h <;>
      simp only [reduceCtorEq] at h
    cases hQ : sqrtI ‹Interval ℚ› <;> rw [hQ] at h <;> simp only [reduceCtorEq] at h
    exact ⟨defined_of_enclose hx a hA, nonneg_of_sqrtI hQ (mem_enclose hx a hA)⟩
  | log a, S, h, hd => by
    simp only [slope] at h
    cases ha : slope box k a <;> cases hA : enclose box a <;> rw [ha, hA] at h <;>
      simp only [reduceCtorEq] at h
    rename_i Sa A
    cases hD : divI (Interval.const 1) A <;> rw [hD] at h <;> simp only [reduceCtorEq] at h
    refine ⟨defined_of_enclose hx a hA, ?_⟩
    unfold divI at hD
    split_ifs at hD with h1 h2
    · exact lt_of_lt_of_le (by simp only [toR]; exact_mod_cast h1) (mem_enclose hx a hA).1
    · have h3 : ((A.hi : ℚ) : ℝ) < 0 := by exact_mod_cast h2
      exact absurd (hd.2.trans_le (mem_enclose hx0 a hA).2) (not_lt.2 h3.le)
  | asin a, S, h, _ => by
    simp only [slope] at h
    cases ha : slope box k a <;> cases hA : enclose box a <;> rw [ha, hA] at h <;>
      simp only [reduceCtorEq] at h
    cases hQ : sqrtI (Interval.sub (Interval.const 1) (powI ‹Interval ℚ› 2)) <;> rw [hQ] at h <;>
      simp only [reduceCtorEq] at h
    have hm : 0 ≤ 1 - eval x a ^ 2 := by
      refine nonneg_of_sqrtI hQ ?_
      rw [toR_sub]
      exact Interval.mem_sub mem_one (mem_powI (mem_enclose hx a hA) 2)
    exact ⟨defined_of_enclose hx a hA, abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by linarith))⟩
  | table a pts, S, h, _ => by
    simp only [slope] at h
    cases ha : slope box k a <;> cases hA : enclose box a <;> rw [ha, hA] at h <;>
      simp only [reduceCtorEq] at h
    cases hD : tableSlope pts ‹Interval ℚ› <;> rw [hD] at h <;> simp only [reduceCtorEq] at h
    unfold tableSlope at hD
    split_ifs at hD with hc
    exact ⟨defined_of_enclose hx a hA, spans_of_table (mem_enclose hx a hA) hc.2.1⟩
  | curve a pts, S, h, _ => by
    simp only [slope] at h
    cases ha : slope box k a <;> cases hA : enclose box a <;> rw [ha, hA] at h <;>
      simp only [reduceCtorEq] at h
    cases hD : curveSlope pts ‹Interval ℚ› <;> rw [hD] at h <;> simp only [reduceCtorEq] at h
    unfold curveSlope at hD
    split_ifs at hD with hc
    exact ⟨defined_of_enclose hx a hA, spans_of_curve (mem_enclose hx a hA) hc.2.1⟩
  | table2 a b rows, S, h, _ => by
    simp only [slope] at h
    cases ha : slope box k a <;> cases hA : enclose box a <;> cases hb : slope box k b <;>
      cases hB : enclose box b <;> rw [ha, hA, hb, hB] at h <;> simp only [reduceCtorEq] at h
    unfold table2Slope at h
    split_ifs at h with hc
    exact ⟨defined_of_enclose hx a hA, defined_of_enclose hx b hB,
      spans_of_table2 (mem_enclose hx a hA) (mem_enclose hx b hB) hc.2.1⟩
  | curve2 a b rows, S, h, _ => by
    simp only [slope] at h
    cases ha : slope box k a <;> cases hA : enclose box a <;> cases hb : slope box k b <;>
      cases hB : enclose box b <;> rw [ha, hA, hb, hB] at h <;> simp only [reduceCtorEq] at h
    unfold curve2Slope at h
    split_ifs at h with hc
    exact ⟨defined_of_enclose hx a hA, defined_of_enclose hx b hB,
      spans_of_curve2 (mem_enclose hx a hA) (mem_enclose hx b hB) hc.2.1⟩

/-- Where the range of `logOf f` exists, `f` is defined. -/
theorem defined_of_logOf {box : Array (Interval ℚ)} {x : ℕ → ℝ} (hx : InBox box x) :
    ∀ (f : Formula) {I : Interval ℚ}, enclose box (logOf f) = some I → Defined x f := by
  intro f
  induction f with
  | mul a b iha ihb | minOf a b iha ihb =>
    intro I h
    simp only [logOf, enclose] at h
    cases ha : enclose box (logOf a) <;> cases hb : enclose box (logOf b) <;>
      rw [ha, hb] at h <;> simp only [reduceCtorEq] at h
    exact ⟨iha ha, ihb hb⟩
  | div a b iha ihb =>
    intro I h
    simp only [logOf, enclose] at h
    cases ha : enclose box (logOf a) <;> cases hb : enclose box (logOf b) <;>
      rw [ha, hb] at h <;> simp only [reduceCtorEq] at h
    exact ⟨iha ha, ihb hb, (eval_logOf hx b hb).1.ne'⟩
  | pow a n iha =>
    intro I h
    simp only [logOf, enclose] at h
    cases ha : enclose box (logOf a) <;> rw [ha] at h <;> simp only [reduceCtorEq] at h
    exact iha ha
  | exp a _ => exact fun h => defined_of_enclose hx a h
  | sqrt a iha =>
    intro I h
    simp only [logOf, enclose] at h
    cases ha : enclose box (logOf a)
    · rw [ha] at h
      simp at h
    · exact ⟨iha ha, (eval_logOf hx a ha).1.le⟩
  | _ => exact fun h => (defined_of_enclose hx (log _) h).1

/-! ### What a check that passes shows -/

lemma defined_of_dirOk {up : Bool} {f : Formula} {box : Array (Interval ℚ)} {k : ℕ}
    (h : dirOk up f box k = true) {x0 x : ℕ → ℝ} (hx0 : InBox box x0) (hx : InBox box x)
    (hd : Defined x0 f) : Defined x f := by
  unfold dirOk at h
  rcases Bool.or_eq_true _ _ ▸ h with h1 | h2
  · split at h1
    · rename_i S hS
      exact defined_of_slope hx0 hx f hS hd
    · exact absurd h1 (by simp)
  · simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h2
    obtain ⟨⟨I, hI⟩, -⟩ := h2
    exact defined_of_logOf hx f hI

/-- Pinning leaves the box as it is, or some input passed `dirOk`. -/
lemma pinAll_same_or (toMin : Bool) (f : Formula) (box0 : Array (Interval ℚ)) :
    ∀ (ks : List ℕ) (b : Array (Interval ℚ)), pinAll toMin f box0 ks b = b ∨
      ∃ up k, dirOk up f box0 k = true
  | [], _ => Or.inl rfl
  | k :: ks, b => by
    by_cases h1 : dirOk true f box0 k = true
    · exact Or.inr ⟨true, k, h1⟩
    by_cases h2 : dirOk false f box0 k = true
    · exact Or.inr ⟨false, k, h2⟩
    have e : pinAt toMin f box0 k b = b := by
      unfold pinAt
      split_ifs <;> rfl
    simp only [pinAll, e]
    exact pinAll_same_or toMin f box0 ks b

lemma pinAll_sub {toMin : Bool} {f : Formula} {box0 : Array (Interval ℚ)} {x : ℕ → ℝ}
    (hx0 : InBox box0 x) : ∀ (ks : List ℕ) (b : Array (Interval ℚ)), Sub b box0 →
      ∀ x', InBox b x' → AsFar toMin (eval x' f) (eval x f) → Sub (pinAll toMin f box0 ks b) box0
  | [], _, hsub, _, _, _ => hsub
  | k :: ks, _, hsub, _, hx', hle => by
    obtain ⟨hsub', x'', hx'', hle'⟩ := pinAt_step k hsub hx0 hx' hle
    exact pinAll_sub hx0 ks _ hsub' x'' hx'' hle'

/-- **If `f` is defined at every point of the pinned box, it is defined at every point of the
box.** -/
theorem defined_of_pinEnd {toMin : Bool} {f : Formula} {box : Array (Interval ℚ)}
    (h : ∀ x', InBox (pinEnd toMin f box) x' → Defined x' f) {x : ℕ → ℝ} (hx : InBox box x) :
    Defined x f := by
  rcases pinAll_same_or toMin f box (List.range box.size) box with e | ⟨up, k, hd⟩
  · exact h x (by rw [pinEnd, e]; exact hx)
  · obtain ⟨x', hx', -⟩ := exists_pinned toMin f hx
    have hsub : Sub (pinEnd toMin f box) box :=
      pinAll_sub hx _ box (sub_refl box) x hx (by cases toMin <;> simp [AsFar])
    exact defined_of_dirOk hd (inBox_of_sub hsub hx') hx (h x' hx')

lemma defined_of_encloseBest {box : Array (Interval ℚ)} {f : Formula} {I : Interval ℚ}
    (h : encloseBest box f = some I) {x : ℕ → ℝ} (hx : InBox box x) : Defined x f := by
  unfold encloseBest at h
  cases h1 : enclose box f <;> rw [h1] at h <;> simp only [reduceCtorEq] at h
  exact defined_of_enclose hx f h1

lemma defined_of_sideOk {toMin : Bool} {f : Formula} {lim : ℚ} {box : Array (Interval ℚ)}
    (h : sideOk toMin f lim box = true) {x : ℕ → ℝ} (hx : InBox box x) : Defined x f := by
  unfold sideOk at h
  split at h
  · exact defined_of_encloseBest ‹_› hx
  · exact absurd h (by simp)

theorem defined_of_checkSide {toMin : Bool} {f : Formula} {lim : ℚ} :
    ∀ (d : ℕ) {box : Array (Interval ℚ)}, checkSide toMin f lim d box = true →
      ∀ {x : ℕ → ℝ}, InBox box x → Defined x f
  | 0, _, h, _, hx => defined_of_pinEnd (fun _ hx' => defined_of_sideOk h hx') hx
  | d + 1, box, h, x, hx => by
    refine defined_of_pinEnd (toMin := toMin) (fun x' hx' => ?_) hx
    simp only [checkSide, Bool.or_eq_true] at h
    rcases h with h | h
    · exact defined_of_sideOk h hx'
    · split_ifs at h with hw
      simp only [Bool.and_eq_true] at h
      rcases mem_halves (hx' _ hw) with hm | hm
      · exact defined_of_checkSide d h.1 (inBox_set hx' hw hm)
      · exact defined_of_checkSide d h.2 (inBox_set hx' hw hm)

/-- **If the check with pinning passes for at least one limit, the formula is defined at every
point of the box**, also at those that the check did not look at. -/
theorem defined_of_checkPinned {f : Formula} {low high : Option ℚ} {d : ℕ}
    {box : Array (Interval ℚ)} (h : checkPinned f low high d box = true)
    (hl : low.isSome ∨ high.isSome) {x : ℕ → ℝ} (hx : InBox box x) : Defined x f := by
  simp only [checkPinned, Bool.and_eq_true] at h
  rcases hl with hl | hl <;> obtain ⟨v, rfl⟩ := Option.isSome_iff_exists.1 hl
  · exact defined_of_checkSide d h.1 hx
  · exact defined_of_checkSide d h.2 hx

lemma defined_of_encloseOkMV {f : Formula} {low high : Option ℚ} {box : Array (Interval ℚ)}
    (h : encloseOkMV f low high box = true) {x : ℕ → ℝ} (hx : InBox box x) : Defined x f := by
  unfold encloseOkMV encloseOk at h
  rcases Bool.or_eq_true_iff.1 h with h | h <;> split at h
  · exact defined_of_enclose hx f ‹_›
  · exact absurd h (by simp)
  · exact defined_of_encloseBest ‹_› hx
  · exact absurd h (by simp)

/-- **If the check that cuts the box passes, the formula is defined at every point of the box.** -/
theorem defined_of_checkSplitMV {f : Formula} {low high : Option ℚ} :
    ∀ (d : ℕ) {box : Array (Interval ℚ)}, checkSplitMV f low high d box = true →
      ∀ {x : ℕ → ℝ}, InBox box x → Defined x f
  | 0, _, h, _, hx => defined_of_encloseOkMV h hx
  | d + 1, box, h, x, hx => by
    simp only [checkSplitMV, Bool.or_eq_true] at h
    rcases h with h | h
    · exact defined_of_encloseOkMV h hx
    · split_ifs at h with hw
      simp only [Bool.and_eq_true] at h
      rcases mem_halves (hx _ hw) with hm | hm
      · exact defined_of_checkSplitMV d h.1 (inBox_set hx hw hm)
      · exact defined_of_checkSplitMV d h.2 (inBox_set hx hw hm)

end Formula

end Englib
