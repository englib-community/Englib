/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Testability: is every fault seen by some test?

A system has faults it should be able to find (a sensor stuck, a wire cut, a memory error), and
tests or checks that run on it (a self-test at start, a health monitor, a test bench). Each
test sees some of the faults. A fault no test sees can stay hidden until it does harm.

## Main definitions

* `Testability.Table n`: `n` faults, the faults each test sees, and for each fault a *witness*:
  which test sees it, and where in that test's list.
* `Testability.Table.Check`: every witness points to its fault.
* `Testability.Table.Sees`: test `k` sees fault `f`.
* `Testability.Table.ApartCheck`: what the checker computes to show that every two faults are
  told apart; `apartB` decides it with plain loops (`apartCheck_of_apartB`).

## Main statements

* `Testability.Table.seen`: **every fault is seen by some test.**
* `Testability.Table.told_apart`: **every two faults are told apart: some test sees one and not
  the other.**

## Implementation notes

The witnesses make the check one look-up per fault. The table says what each test is
*designed* to see; whether it really does is shown by the tests themselves (for example by
injecting each fault).

Telling faults apart without comparing every pair: each fault gets the sorted list of the tests
that see it, read as a number (`2ᵏ` for each test `k`). The faults are put in an order where these
numbers strictly grow, so no two are equal; pointers both ways show each list is exactly right.

## Tags

testability, fault coverage, built-in test, diagnostics

## Summary

- Contents: faults and the tests that see them
- Results: **every fault is seen by some test**

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.Testability

/-- A table of `n` faults and the tests that see them. -/
structure Table (n : ℕ) where
  /-- The faults each test sees. -/
  tests : Array (Array (Fin n))
  /-- For each fault: the test that sees it, and its place in that test's list. -/
  witness : Fin n → ℕ × ℕ

namespace Table

variable {n : ℕ} (t : Table n)

/-- **The exact check**: each fault's witness points to it. -/
def Check : Prop := ∀ f, (t.tests[(t.witness f).1]?.bind (·[(t.witness f).2]?)) = some f

/-- The check, decided by a plain loop (fast on long lists). -/
instance : Decidable t.Check :=
  decidable_of_iff ((List.finRange n).all fun f =>
      (t.tests[(t.witness f).1]?.bind (·[(t.witness f).2]?)) == some f)
    (by simp only [Check, List.all_eq_true, List.mem_finRange, beq_iff_eq, true_implies])

variable {t}

/-- **Every fault is seen by some test.** -/
theorem seen (h : t.Check) (f : Fin n) :
    ∃ (k : ℕ) (s : Array (Fin n)), t.tests[k]? = some s ∧ f ∈ s := by
  have hf := h f
  cases hk : t.tests[(t.witness f).1]? with
  | none => simp [hk] at hf
  | some s =>
    rw [hk, Option.bind_some] at hf
    exact ⟨_, s, hk, Array.mem_of_getElem? hf⟩

/-- Test `k` sees fault `f`. -/
def Sees (k : ℕ) (f : Fin n) : Prop := ∃ s, t.tests[k]? = some s ∧ f ∈ s

/-- The number read from a list of tests: `2ᵏ` for each test `k`. -/
def code (l : List ℕ) : ℕ := (l.map (2 ^ ·)).sum

/-- **What the checker computes to tell faults apart.** `sig f` lists the tests that see fault
`f`, in increasing order. `ptr k j` says where test `k` is in the list of the `j`-th fault it
sees; `back f i` says where fault `f` is in the `i`-th test of its list. `ord` puts the faults in
an order where `code (sig ·)` strictly grows, and `pos` gives each fault's place in it. -/
def ApartCheck (sig : Fin n → Array ℕ) (ptr : ℕ → ℕ → ℕ) (back : Fin n → ℕ → ℕ)
    (ord pos : Fin n → Fin n) : Prop :=
  (∀ k ∈ List.range t.tests.size, ∀ j ∈ List.range (t.tests.getD k #[]).size,
    ∀ g ∈ (t.tests.getD k #[])[j]?, (sig g)[ptr k j]? = some k) ∧
  (∀ f, ∀ i ∈ List.range (sig f).size,
    ∀ k ∈ (sig f)[i]?, (t.tests[k]?.bind (·[back f i]?)) = some f) ∧
  (∀ f, (sig f).toList.IsChain (· < ·)) ∧
  (∀ f, ord (pos f) = f) ∧
  (∀ i : Fin n, ∀ h : i.val + 1 < n,
    code (sig (ord i)).toList < code (sig (ord ⟨i.val + 1, h⟩)).toList)

/-- The same check as plain loops, fast on large tables. -/
def apartB (sig : Fin n → Array ℕ) (ptr : ℕ → ℕ → ℕ) (back : Fin n → ℕ → ℕ)
    (ord pos : Fin n → Fin n) : Bool :=
  ((List.range t.tests.size).all fun k => (List.range (t.tests.getD k #[]).size).all fun j =>
    ((t.tests.getD k #[])[j]?).all fun g => (sig g)[ptr k j]? == some k) &&
  (List.finRange n).all fun f =>
    ((List.range (sig f).size).all fun i => ((sig f)[i]?).all fun k =>
      (t.tests[k]?.bind (·[back f i]?)) == some f) &&
    decide ((sig f).toList.IsChain (· < ·)) && ord (pos f) == f &&
    decide (∀ h : f.val + 1 < n,
      code (sig (ord f)).toList < code (sig (ord ⟨f.val + 1, h⟩)).toList)

/-- **The loops are sound**: when they say yes, the check holds. -/
theorem apartCheck_of_apartB {sig : Fin n → Array ℕ} {ptr : ℕ → ℕ → ℕ} {back : Fin n → ℕ → ℕ}
    {ord pos : Fin n → Fin n} (h : t.apartB sig ptr back ord pos = true) :
    t.ApartCheck sig ptr back ord pos := by
  simp only [apartB, Bool.and_eq_true, List.all_eq_true, Option.all_eq_true, beq_iff_eq,
    decide_eq_true_eq, List.mem_finRange, true_implies] at h
  obtain ⟨hA, hF⟩ := h
  exact ⟨fun k hk j hj g hg => hA k hk j hj g hg, fun f i hi k hk => (hF f).1.1.1 i hi k hk,
    fun f => (hF f).1.1.2, fun f => (hF f).1.2, fun i => (hF i).2⟩

/-- With the pointers, a test is in a fault's list exactly when it sees the fault. -/
theorem mem_sig_iff {sig : Fin n → Array ℕ} {ptr : ℕ → ℕ → ℕ} {back : Fin n → ℕ → ℕ}
    {ord pos : Fin n → Fin n} (h : t.ApartCheck sig ptr back ord pos) (f : Fin n) (k : ℕ) :
    k ∈ (sig f).toList ↔ t.Sees k f := by
  obtain ⟨hA, hB, -, -, -⟩ := h
  constructor
  · intro hk
    obtain ⟨i, hi, hki⟩ := Array.mem_iff_getElem.1 (Array.mem_toList_iff.1 hk)
    have := hB f i (List.mem_range.2 hi) k (by rw [Array.getElem?_eq_getElem hi, hki]; rfl)
    cases hs : t.tests[k]? with
    | none => rw [hs] at this; simp at this
    | some s =>
      rw [hs] at this
      exact ⟨s, hs, Array.mem_of_getElem? this⟩
  · rintro ⟨s, hs, hf⟩
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.1 hf
    have hk : k < t.tests.size := (Array.getElem?_eq_some_iff.1 hs).1
    have hgd : t.tests.getD k #[] = s := by
      simp [Array.getD, hk, (Array.getElem?_eq_some_iff.1 hs).2]
    have := hA k (List.mem_range.2 hk) j (List.mem_range.2 (by rw [hgd]; exact hj)) s[j]
      (by rw [hgd]; simp [hj])
    exact Array.mem_toList_iff.2 (Array.mem_of_getElem? this)

/-- Strictly growing along the order, so the codes of two places differ. -/
theorem code_lt {sig : Fin n → Array ℕ} {ord : Fin n → Fin n}
    (h : ∀ i : Fin n, ∀ h : i.val + 1 < n,
      code (sig (ord i)).toList < code (sig (ord ⟨i.val + 1, h⟩)).toList) :
    ∀ (d : ℕ) (i j : Fin n), j.val = i.val + d + 1 →
      code (sig (ord i)).toList < code (sig (ord j)).toList := by
  intro d
  induction d with
  | zero =>
    intro i j hj
    have hlt : i.val + 1 < n := by omega
    rw [show j = ⟨i.val + 1, hlt⟩ from Fin.ext (by simp; omega)]
    exact h i hlt
  | succ d ih =>
    intro i j hj
    have hm : i.val + d + 1 < n := by omega
    have hlt : i.val + d + 1 + 1 < n := by omega
    rw [show j = ⟨i.val + d + 1 + 1, hlt⟩ from Fin.ext (by simp; omega)]
    exact (ih i ⟨i.val + d + 1, hm⟩ rfl).trans (h ⟨i.val + d + 1, hm⟩ hlt)

/-- **Every two faults are told apart: some test sees one and not the other.** -/
theorem told_apart {sig : Fin n → Array ℕ} {ptr : ℕ → ℕ → ℕ} {back : Fin n → ℕ → ℕ}
    {ord pos : Fin n → Fin n} (h : t.ApartCheck sig ptr back ord pos) {f g : Fin n}
    (hfg : f ≠ g) : ∃ k, ¬ (t.Sees k f ↔ t.Sees k g) := by
  by_contra hno
  push Not at hno
  -- the two lists hold the same tests, and both are strictly increasing: they are equal
  have hsame : ∀ k, k ∈ (sig f).toList ↔ k ∈ (sig g).toList := fun k => by
    rw [mem_sig_iff h, mem_sig_iff h]; exact hno k
  have hsf := List.isChain_iff_pairwise.1 (h.2.2.1 f)
  have hsg := List.isChain_iff_pairwise.1 (h.2.2.1 g)
  have heq : (sig f).toList = (sig g).toList :=
    List.Perm.eq_of_pairwise (fun a _ _ _ h1 h2 => absurd (h1.trans h2) (lt_irrefl a)) hsf hsg
      ((List.perm_ext_iff_of_nodup (hsf.imp ne_of_lt) (hsg.imp ne_of_lt)).2 hsame)
  -- but their places in the order differ, so their codes differ
  have hpos : pos f ≠ pos g := fun he => hfg (by rw [← h.2.2.2.1 f, ← h.2.2.2.1 g, he])
  have hf' := h.2.2.2.1 f
  have hg' := h.2.2.2.1 g
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hpos) with hl | hl
  · have := code_lt h.2.2.2.2 (pos g - pos f - 1) (pos f) (pos g) (by omega)
    rw [hf', hg', heq] at this
    exact lt_irrefl _ this
  · have := code_lt h.2.2.2.2 (pos f - pos g - 1) (pos g) (pos f) (by omega)
    rw [hf', hg', heq] at this
    exact lt_irrefl _ this

end Table

end Englib.Testability
