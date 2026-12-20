/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.IntRange.Defs
public import Mathlib.Order.MinMax
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Tactic.Linarith

/-!
# Integer ranges: no overflow for every input; tables of integer cases

Code computes with integers of fixed width: an operation whose exact result leaves the type
overflows (wraps around, saturates, or is undefined, depending on the language). Here a
computation is a list of nodes, each an operation on earlier nodes (`+`, `-`, `·`, negation, least
and greatest, absolute value, division and remainder by a positive constant rounded toward zero,
shifts by a constant, saturation), and some nodes declare a range: their type, or a range
claimed for an output. Intervals of the inputs give intervals of every node, in one pass; where
they are too wide, a tree of splits cuts the inputs into pieces checked one by one.

A loop is a computation run again and again: state variables carry a value from one pass to the
next, and their declared ranges are an invariant. The check covers one pass with the state
anywhere in its ranges; by induction, no node overflows at any pass.

A table of cases over integer variables (each case a box: every variable within an interval)
has no gap and no overlap when exactly one case applies at every point of the domain. A tree of
splits cuts the domain until each piece meets exactly one case and lies inside it; the cases
meeting a piece are passed down, so a case far from a piece is never looked at again. Over the
integers, `x ≤ 3` and `x ≥ 4` leave no gap.

## Main definitions

* `IntRange.Op`, `IntRange.Program`, `IntRange.Program.check`.
* `IntRange.Table`, `IntRange.Table.check`.

## Main statements

* `IntRange.Program.check_sound`: **if the check passes, then for all values of the variables
  within their ranges, every node with a declared range stays in it, and every state variable's
  next value stays in its range**.
* `IntRange.Program.run_valid`: **in a loop that starts within the ranges, takes its inputs
  within their ranges and updates its state by the program, the values stay within their ranges
  at every pass**, so the declared ranges hold at every pass.
* `IntRange.Table.check_sound`: **if the check of a table passes, exactly one case applies at
  every integer point of the domain**.

## Implementation notes

The values are mathematical integers: the theorem shows that each node's exact value lies in
its declared range, so that code computing in that type gets the exact value. Which type each
operation of the code computes in (the promotions of C, for instance) is the producer's
declaration, not checked. Division and remainder are by constants: by a variable, they need a
divisor whose range excludes 0, not covered here.

## Summary

- Contents: integer computations and loops with declared ranges (types); tables of cases over
  integer variables
- Results: **no overflow for every input within its range**, at every pass of a loop, from
  interval evaluation on pieces of the inputs; **no gap and no overlap** in a table of cases
-/

@[expose] public section

namespace Englib

namespace IntRange

/-- `x` lies in the interval `p`. -/
def Mem (x : Int) (p : Int × Int) : Prop := p.1 ≤ x ∧ x ≤ p.2

/-- The product of two integers in intervals lies between the least and greatest products of
their ends. -/
theorem mul_mem {x y : Int} {p q : Int × Int} (hx : Mem x p) (hy : Mem y q) :
    Mem (x * y) (hull4 (p.1 * q.1) (p.1 * q.2) (p.2 * q.1) (p.2 * q.2)) := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  simp only [Mem, hull4, min_le_iff, le_max_iff]
  rcases le_total 0 y with h0 | h0 <;> rcases le_total 0 p.1 with h1 | h1 <;>
    rcases le_total 0 p.2 with h2 | h2 <;>
    first
    | (constructor <;>
        first
        | (left; left; nlinarith) | (left; right; nlinarith)
        | (right; left; nlinarith) | (right; right; nlinarith))

/-- The remainder of `a` by `k > 0`, rounded toward zero, lies in the interval `Op.ival` gives:
of the sign of `a`, at most `|a|` and at most `k - 1` in size. -/
theorem tmod_mem {a k : Int} {p : Int × Int} (hk : 0 < k) (ha : Mem a p) :
    Mem (a.tmod k)
      (if 0 ≤ p.1 then 0 else max p.1 (1 - k), if p.2 ≤ 0 then 0 else min p.2 (k - 1)) := by
  obtain ⟨h1, h2⟩ := ha
  have key : ∀ b : Int, 0 ≤ b → 0 ≤ b.tmod k ∧ b.tmod k ≤ b ∧ b.tmod k ≤ k - 1 := by
    intro b hb
    have e := Int.tmod_def b k
    have hq := Int.tdiv_nonneg hb hk.le
    have hlt := Int.tmod_lt_of_pos b hk
    refine ⟨Int.tmod_nonneg k hb, ?_, by omega⟩
    nlinarith
  unfold Mem
  rcases le_total 0 a with ha | ha
  · obtain ⟨k1, k2, k3⟩ := key a ha
    constructor
    · split_ifs <;> omega
    · split_ifs <;> omega
  · obtain ⟨k1, k2, k3⟩ := key (-a) (by omega)
    rw [Int.neg_tmod] at k1 k2 k3
    constructor
    · split_ifs <;> omega
    · split_ifs <;> omega

/-- **One operation**: if the variables lie in their intervals and the earlier nodes in theirs,
the operation's value lies in its interval. -/
theorem Op.eval_mem {nV : Nat} {o : Op} (ho : o.ok nV = true) {v : Nat → Int}
    {b : Nat → Int × Int} (hv : ∀ x < nV, Mem (v x) (b x)) {va : Array Int}
    {ia : Array (Int × Int)} (hacc : ∀ i, Mem (va.getD i 0) (ia.getD i (0, 0))) :
    Mem (o.eval v va) (o.ival b ia) := by
  cases o with
  | const k => exact ⟨le_rfl, le_rfl⟩
  | var x =>
    simp only [Op.ok, decide_eq_true_eq] at ho
    exact hv x ho
  | add a c =>
    obtain ⟨h1, h2⟩ := hacc a
    obtain ⟨h3, h4⟩ := hacc c
    exact ⟨by simp only [Op.eval, Op.ival]; omega, by simp only [Op.eval, Op.ival]; omega⟩
  | sub a c =>
    obtain ⟨h1, h2⟩ := hacc a
    obtain ⟨h3, h4⟩ := hacc c
    exact ⟨by simp only [Op.eval, Op.ival]; omega, by simp only [Op.eval, Op.ival]; omega⟩
  | mul a c => exact mul_mem (hacc a) (hacc c)
  | neg a =>
    obtain ⟨h1, h2⟩ := hacc a
    exact ⟨by simp only [Op.eval, Op.ival]; omega, by simp only [Op.eval, Op.ival]; omega⟩
  | min a c =>
    obtain ⟨h1, h2⟩ := hacc a
    obtain ⟨h3, h4⟩ := hacc c
    simp only [Mem, Op.eval, Op.ival, le_min_iff, min_le_iff]
    omega
  | max a c =>
    obtain ⟨h1, h2⟩ := hacc a
    obtain ⟨h3, h4⟩ := hacc c
    simp only [Mem, Op.eval, Op.ival, le_max_iff, max_le_iff]
    omega
  | abs a =>
    obtain ⟨h1, h2⟩ := hacc a
    simp only [Mem, Op.eval, Op.ival]
    split_ifs <;> (try simp only [le_max_iff]) <;> omega
  | div a k =>
    simp only [Op.ok, decide_eq_true_eq] at ho
    obtain ⟨h1, h2⟩ := hacc a
    exact ⟨Int.tdiv_le_tdiv ho h1, Int.tdiv_le_tdiv ho h2⟩
  | rem a k =>
    simp only [Op.ok, decide_eq_true_eq] at ho
    by_cases hq : ((ia.getD a (0, 0)).1).tdiv k = ((ia.getD a (0, 0)).2).tdiv k
    · simp only [Op.eval, Op.ival, hq, ↓reduceIte]
      obtain ⟨h1, h2⟩ := hacc a
      have q1 := Int.tdiv_le_tdiv ho h1
      have q2 := Int.tdiv_le_tdiv ho h2
      have hq' : (va.getD a 0).tdiv k = ((ia.getD a (0, 0)).1).tdiv k := by omega
      refine ⟨?_, ?_⟩ <;> simp only [Int.tmod_def] <;> rw [hq'] <;> [skip; rw [hq]] <;> omega
    · simp only [Op.eval, Op.ival, hq, ↓reduceIte]
      exact tmod_mem ho (hacc a)
  | shl a k =>
    obtain ⟨h1, h2⟩ := hacc a
    have hp : (0 : Int) ≤ 2 ^ k := by positivity
    exact ⟨Int.mul_le_mul_of_nonneg_right h1 hp, Int.mul_le_mul_of_nonneg_right h2 hp⟩
  | shr a k =>
    obtain ⟨h1, h2⟩ := hacc a
    have hp : (0 : Int) < 2 ^ k := by positivity
    exact ⟨Int.ediv_le_ediv hp h1, Int.ediv_le_ediv hp h2⟩
  | clamp a lo hi =>
    obtain ⟨h1, h2⟩ := hacc a
    simp only [Mem, Op.eval, Op.ival]
    constructor
    · exact max_le_max le_rfl (min_le_min h1 le_rfl)
    · exact max_le_max le_rfl (min_le_min h2 le_rfl)

/-- Reading an array after a push. -/
theorem getD_push {α : Type} (a : Array α) (x d : α) (i : Nat) :
    (a.push x).getD i d = if i = a.size then x else a.getD i d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split_ifs <;> simp_all

/-- **Every node**: if the variables lie in their intervals, every node lies in its interval. -/
theorem Program.values_mem (P : Program) (hok : P.ops.all (Op.ok P.nV) = true) {v : Nat → Int}
    {b : Nat → Int × Int} (hv : ∀ x < P.nV, Mem (v x) (b x)) (i : Nat) :
    Mem ((P.values v).getD i 0) ((P.intervals b).getD i (0, 0)) := by
  unfold Program.values Program.intervals
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have hall : ∀ o ∈ P.ops.toList, o.ok P.nV = true := by
    intro o ho
    simp only [Array.all_eq_true_iff_forall_mem] at hok
    exact hok o (Array.mem_toList_iff.1 ho)
  suffices ∀ (l : List Op), (∀ o ∈ l, o.ok P.nV = true) → ∀ (va : Array Int)
      (ia : Array (Int × Int)), va.size = ia.size →
      (∀ i, Mem (va.getD i 0) (ia.getD i (0, 0))) →
      (∀ i, Mem ((l.foldl (fun acc o => acc.push (o.eval v acc)) va).getD i 0)
        ((l.foldl (fun acc o => acc.push (o.ival b acc)) ia).getD i (0, 0))) by
    exact this _ hall #[] #[] rfl (fun i => by simp [Mem]) i
  intro l
  induction l with
  | nil => intro _ va ia _ h; exact h
  | cons o l ih =>
    intro hl va ia hs h
    simp only [List.foldl_cons]
    refine ih (fun o' h' => hl o' (List.mem_cons_of_mem _ h')) _ _ (by simp [hs]) ?_
    intro j
    rw [getD_push, getD_push]
    by_cases hj : j = va.size
    · simp only [hj, ← hs, ↓reduceIte]
      exact Op.eval_mem (hl o List.mem_cons_self) hv h
    · simp only [hj, ← hs, ↓reduceIte]
      exact h j

/-- What `leafOk` proves on its cell. -/
def Program.Good (P : Program) (v : Nat → Int) : Prop :=
  (∀ i < P.ops.size, ∀ q, P.bound.getD i none = some q → Mem ((P.values v).getD i 0) q) ∧
  ∀ x i, (x, i) ∈ P.next → Mem ((P.values v).getD i 0) (P.rangeCell x)

/-- **A leaf that passes**: all values in its cell are `Good`. -/
theorem Program.leafOk_sound {P : Program} (hok : P.ops.all (Op.ok P.nV) = true)
    {b : Nat → Int × Int} (h : P.leafOk b = true) {v : Nat → Int}
    (hv : ∀ x < P.nV, Mem (v x) (b x)) : P.Good v := by
  simp only [leafOk, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Array.all_eq_true_iff_forall_mem] at h
  obtain ⟨hb, hn⟩ := h
  have hm := P.values_mem hok hv
  refine ⟨fun i hi q hq => ?_, fun x i hxi => ?_⟩
  · have := hb i hi
    rw [hq] at this
    simp only [sub, Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨m1, m2⟩ := hm i
    exact ⟨le_trans this.1 m1, le_trans m2 this.2⟩
  · have := hn _ hxi
    simp only [sub, Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨m1, m2⟩ := hm i
    exact ⟨le_trans this.1 m1, le_trans m2 this.2⟩

/-- **A tree that passes covers its cell**: all values in the cell are `Good`. -/
theorem Program.splitOk_sound {P : Program} (hok : P.ops.all (Op.ok P.nV) = true) :
    ∀ (b : Nat → Int × Int) (t : Split), P.splitOk b t = true → ∀ v : Nat → Int,
      (∀ x < P.nV, Mem (v x) (b x)) → P.Good v
  | b, .leaf, h, v, hv => leafOk_sound hok h hv
  | b, .split x c le gt, h, v, hv => by
    simp only [splitOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hx, hle⟩, hgt⟩ := h
    by_cases hc : v x ≤ c
    · refine splitOk_sound hok _ le hle v fun y hy => ?_
      have := hv y hy
      unfold setCell Mem at *
      split_ifs with hyx
      · subst hyx; simp only; omega
      · exact this
    · refine splitOk_sound hok _ gt hgt v fun y hy => ?_
      have := hv y hy
      unfold setCell Mem at *
      split_ifs with hyx
      · subst hyx; simp only; omega
      · exact this

/-- **If the check passes, every node with a declared range stays in it and every next value of
a state variable stays in that variable's range**, for all values of the variables within their
ranges. -/
theorem Program.check_sound {P : Program} {t : Split} (h : P.check t = true) {v : Nat → Int}
    (hv : ∀ x < P.nV, Mem (v x) (P.rangeCell x)) : P.Good v := by
  simp only [check, Bool.and_eq_true] at h
  exact splitOk_sound h.1 _ t h.2 v hv

/-- **A loop stays within its ranges at every pass.** The values `s n` of pass `n` start within
the ranges; at each pass, each variable either is a state variable updated by its node, or is
within its range (a fresh input). Then at every pass the values are within their ranges and every
declared range holds (`Good`). -/
theorem Program.run_valid {P : Program} {t : Split} (h : P.check t = true)
    (s : Nat → Nat → Int) (h0 : ∀ x < P.nV, Mem (s 0 x) (P.rangeCell x))
    (hstep : ∀ n, ∀ x < P.nV,
      (∃ i, (x, i) ∈ P.next ∧ s (n + 1) x = (P.values (s n)).getD i 0) ∨
        Mem (s (n + 1) x) (P.rangeCell x)) :
    ∀ n, (∀ x < P.nV, Mem (s n x) (P.rangeCell x)) ∧ P.Good (s n)
  | 0 => ⟨h0, check_sound h h0⟩
  | n + 1 => by
    have ih := run_valid h s h0 hstep n
    have hv : ∀ x < P.nV, Mem (s (n + 1) x) (P.rangeCell x) := by
      intro x hx
      rcases hstep n x hx with ⟨i, hi, he⟩ | hm
      · rw [he]; exact ih.2.2 x i hi
      · exact hm
    exact ⟨hv, check_sound h hv⟩

/-! ### Tables of cases -/

/-- Case `k` exists and the values `v` lie in its box. -/
def Table.In (T : Table) (k : Nat) (v : Nat → Int) : Prop :=
  k < T.cases.size ∧ ∀ x < T.nV, Mem (v x) (T.box k x)

theorem Table.meets_of {T : Table} {b : Nat → Int × Int} {k : Nat} {v : Nat → Int}
    (hv : ∀ x < T.nV, Mem (v x) (b x)) (hk : T.In k v) : T.meets b k = true := by
  simp only [meets, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  intro x hx
  have := hv x hx
  have := hk.2 x hx
  unfold Mem at *
  omega

/-- **A tree that passes**: on its cell, if every case containing a point of the cell is a
candidate, then exactly one case contains each point. -/
theorem Table.splitOk_sound {T : Table} :
    ∀ (b : Nat → Int × Int) (cand : List Nat) (t : Program.Split), T.splitOk b cand t = true →
      (∀ k ∈ cand, k < T.cases.size) → ∀ v : Nat → Int, (∀ x < T.nV, Mem (v x) (b x)) →
        (∀ k, T.In k v → k ∈ cand) → ∃ k ∈ cand, T.In k v ∧ ∀ k', T.In k' v → k' = k
  | b, cand, .leaf, h, hcs, v, hv, hc => by
    simp only [splitOk] at h
    split at h
    · rename_i k hk
      have hkc : k ∈ cand := by
        have : k ∈ cand.filter (T.meets b) := by rw [hk]; exact List.mem_singleton_self k
        exact (List.mem_filter.1 this).1
      refine ⟨k, hkc, ?_, ?_⟩
      · refine ⟨hcs k hkc, fun x hx => ?_⟩
        simp only [contains, List.all_eq_true, List.mem_range, Bool.and_eq_true,
          decide_eq_true_eq] at h
        have := h x hx
        have := hv x hx
        unfold Mem at *
        omega
      · intro k' hk'
        have : k' ∈ cand.filter (T.meets b) :=
          List.mem_filter.2 ⟨hc k' hk', meets_of hv hk'⟩
        rw [hk] at this
        exact List.mem_singleton.1 this
    · exact absurd h (by simp)
  | b, cand, .split x c le gt, h, hcs, v, hv, hc => by
    simp only [splitOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hx, hle⟩, hgt⟩ := h
    have hc' : ∀ k, T.In k v → k ∈ cand.filter (T.meets b) :=
      fun k hk => List.mem_filter.2 ⟨hc k hk, meets_of hv hk⟩
    have sub : ∀ k ∈ cand.filter (T.meets b), k ∈ cand := fun k hk => (List.mem_filter.1 hk).1
    by_cases hcv : v x ≤ c
    · obtain ⟨k, hk, h1, h2⟩ := splitOk_sound _ _ le hle (fun k hk => hcs k (sub k hk)) v
        (fun y hy => by
        have := hv y hy
        unfold Program.setCell Mem at *
        split_ifs with hyx
        · subst hyx; simp only; omega
        · exact this) hc'
      exact ⟨k, sub k hk, h1, h2⟩
    · obtain ⟨k, hk, h1, h2⟩ := splitOk_sound _ _ gt hgt (fun k hk => hcs k (sub k hk)) v
        (fun y hy => by
        have := hv y hy
        unfold Program.setCell Mem at *
        split_ifs with hyx
        · subst hyx; simp only; omega
        · exact this) hc'
      exact ⟨k, sub k hk, h1, h2⟩

/-- **If the check of a table passes, exactly one case applies at every point of the domain**:
no gap and no overlap, over the integers. -/
theorem Table.check_sound {T : Table} {t : Program.Split} (h : T.check t = true) {v : Nat → Int}
    (hv : ∀ x < T.nV, Mem (v x) (T.rangeCell x)) :
    ∃ k, T.In k v ∧ ∀ k', T.In k' v → k' = k := by
  obtain ⟨k, -, h1, h2⟩ := Table.splitOk_sound _ _ t h (fun k hk => List.mem_range.1 hk) v hv
    (fun k hk => List.mem_range.2 hk.1)
  exact ⟨k, h1, h2⟩

end IntRange

end Englib
