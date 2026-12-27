/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Experiment.Covering.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Perm.Subperm
public import Mathlib.Data.Nat.Bitwise

/-!
# Covering arrays: every combination of a few levels in at least one test

A product or a program has many options, and testing every configuration is out of reach. A failure
is often caused by a few options together. A *covering array of strength `t`* is a list of tests in
which every combination of levels of any `t` factors appears at least once.

Some configurations are not permitted (this option needs that one). A combination of `t` levels may
then be impossible although it is not forbidden itself: each way to complete it holds a forbidden
one. Such a combination cannot be asked of a plan, but it must not be left out in silence either:
here each is proved impossible, or listed as not covered.

## Main definitions

* `Covering.permitted`: a test with a level of each factor and no forbidden combination.
* `Covering.Problem`: the factors, the tests, the strength, and the claims.
* `Covering.Covers T levels S a`: some test of `T` gives each factor `j` of `S` the level `a j`.

## Main statements

* `Covering.Problem.covered`: **every combination of levels of `t` factors is in a test, or is in no
  permitted test at all, or holds one that the plan lists as not covered**.
* `Covering.Problem.permitted_of_mem`: every test of the plan is permitted.
* `Covering.Problem.le_length`: **every plan of permitted tests that covers all the possible
  combinations has at least as many tests as the bound given**.

## Implementation notes

An impossible combination `c` is shown by one factor `f`: for each level of `f`, that level and `c`
together hold a combination already known to be impossible. Steps of this kind are enough to find
every impossible combination.

What a plan of strength `t` misses: a failure that needs `t + 1` levels together may not show.

## References

* D. R. Kuhn, R. N. Kacker, Y. Lei, *Practical Combinatorial Testing*, NIST Special Publication
  800-142 (2010), <https://doi.org/10.6028/NIST.SP.800-142>.

## Tags

covering array, combinatorial testing, pairwise, t-way, constraint, configuration, software

## Summary

- Contents: a plan of tests of factors with any numbers of levels, with forbidden combinations
- Results: **every combination of `t` levels is in a test, or proved impossible, or listed; a lower
  bound on the number of tests of any such plan**
-/

@[expose] public section

open Finset

namespace Englib

namespace Covering

/-! ### Impossible combinations -/

theorem Combo.inTest_iff {c : Combo} {x : Array ℕ} :
    c.inTest x = true ↔ ∀ p ∈ c, x.getD p.1 0 = p.2 := by
  simp [Combo.inTest]

theorem Combo.within_iff {c d : Combo} : c.within d = true ↔ ∀ p ∈ c, p ∈ d := by
  simp only [Combo.within, List.all_eq_true, List.contains_iff_mem]

/-- **No permitted test has a combination that `impossibleOk` accepts.** -/
theorem impossibleOk_sound {levels : Array ℕ} {x : Array ℕ}
    (hx : ∀ j < levels.size, x.getD j 0 < levels.getD j 0) :
    ∀ (l : List (Combo × ℕ)) (known : List Combo), (∀ c ∈ known, c.inTest x = false) →
      impossibleOk levels known l = true → ∀ c ∈ l, c.1.inTest x = false
  | [], _, _, _ => by simp
  | (c, f) :: r, known, hk, h => by
    simp only [impossibleOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, List.any_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hc : c.inTest x = false := by
      by_contra hc
      rw [Bool.not_eq_false, Combo.inTest_iff] at hc
      obtain ⟨d, hd, hw⟩ := h2 _ (hx f h1)
      have := hk d hd
      rw [← Bool.not_eq_true, Combo.inTest_iff] at this
      refine this fun p hp => ?_
      rcases List.mem_cons.1 (Combo.within_iff.1 hw p hp) with rfl | hp
      · rfl
      · exact hc p hp
    have := impossibleOk_sound hx r (c :: known) (by simpa [hc] using hk) h3
    simpa [hc] using this

/-! ### The scan -/

theorem Tally.le_note (cores listed : List Combo) (c : Combo) (s : Tally) :
    s.missing ≤ (s.note cores listed c).missing := by
  unfold Tally.note; split_ifs <;> simp

/-- A combination that no test has is excused. -/
theorem Tally.note_zero {cores listed : List Combo} {c : Combo} {s : Tally}
    (h : (s.note cores listed c).missing = 0) : ∃ d ∈ cores ++ listed, Combo.within d c = true := by
  unfold Tally.note at h
  split_ifs at h with h1 h2
  · obtain ⟨d, hd, hw⟩ := List.any_eq_true.1 h1
    exact ⟨d, by simp [hd], hw⟩
  · obtain ⟨d, hd, hw⟩ := List.any_eq_true.1 h2
    exact ⟨d, by simp [hd], hw⟩

theorem le_foldl {step : Tally → ℕ → Tally} (mono : ∀ s a, s.missing ≤ (step s a).missing) :
    ∀ (l : List ℕ) (s : Tally), s.missing ≤ (l.foldl step s).missing
  | [], _ => le_rfl
  | a :: l, s => (mono s a).trans (le_foldl mono l (step s a))

theorem foldl_zero {step : Tally → ℕ → Tally} (mono : ∀ s a, s.missing ≤ (step s a).missing) :
    ∀ (l : List ℕ) (s : Tally), (l.foldl step s).missing = 0 →
      ∀ a ∈ l, ∃ s', (step s' a).missing = 0
  | [], _, _ => by simp
  | a :: l, s, h => by
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨s, Nat.le_zero.1 (h ▸ le_foldl mono l (step s b))⟩
    · exact foldl_zero mono l (step s a) h b hb

theorem le_scan (cores listed : List Combo) :
    ∀ (t : ℕ) (fs : List (ℕ × ℕ)) (rows : List (Array ℕ)) (c : Combo) (s : Tally),
      s.missing ≤ (scan cores listed t fs rows c s).missing
  | 0, fs, rows, c, s => by
    unfold scan; split_ifs
    · exact Tally.le_note ..
    · exact le_rfl
  | t + 1, [], rows, c, s => by unfold scan; rfl
  | 1, (j, v) :: fs, rows, c, s => by
    unfold scan
    refine le_trans ?_ (le_scan cores listed 1 fs rows c _)
    split_ifs
    · exact le_rfl
    · refine le_foldl (fun s a => ?_) _ s
      split_ifs
      · exact le_rfl
      · exact Tally.le_note ..
  | t + 2, (j, v) :: fs, rows, c, s => by
    unfold scan
    refine le_trans ?_ (le_scan cores listed (t + 2) fs rows c _)
    exact le_foldl (fun s a => le_scan cores listed (t + 1) fs _ _ s) _ s

theorem testBit_seen {j a : ℕ} : ∀ (rows : List (Array ℕ)) (m : ℕ),
    (rows.foldl (fun m x => m ||| 2 ^ x.getD j 0) m).testBit a = true →
      m.testBit a = true ∨ ∃ x ∈ rows, x.getD j 0 = a
  | [], m, h => Or.inl h
  | y :: rows, m, h => by
    rcases testBit_seen rows _ h with h | ⟨x, hx, he⟩
    · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨y, by simp, h⟩
    · exact Or.inr ⟨x, by simp [hx], he⟩

/-- **If the scan finds nothing missing, every combination is in a test or excused**: for each
choice `T` of `t` of the factors, with their levels `a`. -/
theorem scan_sound {cores listed : List Combo} (a : ℕ → ℕ) :
    ∀ (t : ℕ) (fs : List (ℕ × ℕ)) (rows : List (Array ℕ)) (c : Combo) (s : Tally),
      (scan cores listed t fs rows c s).missing = 0 →
      ∀ T : List (ℕ × ℕ), T.Sublist fs → T.length = t → (∀ p ∈ T, a p.1 < p.2) →
        (∃ x ∈ rows, ∀ p ∈ T, x.getD p.1 0 = a p.1) ∨
          ∃ d ∈ cores ++ listed, ∀ q ∈ d, q ∈ c ∨ ∃ p ∈ T, q = (p.1, a p.1)
  | 0, fs, rows, c, s, h, T, _, hT, _ => by
    obtain rfl := List.length_eq_zero_iff.1 hT
    unfold scan at h
    split_ifs at h with h1
    · obtain ⟨d, hd, hw⟩ := Tally.note_zero h
      exact Or.inr ⟨d, hd, fun q hq => Or.inl (Combo.within_iff.1 hw q hq)⟩
    · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil rows (by simpa using h1)
      exact Or.inl ⟨x, hx, by simp⟩
  | t + 1, [], _, _, _, _, T, hs, hT, _ => by
    obtain rfl := List.sublist_nil.1 hs
    simp at hT
  | 1, (j, v) :: fs, rows, c, s, h, T, hs, hT, ha => by
    unfold scan at h
    cases hs with
    | cons _ hs => exact scan_sound a 1 fs rows c _ h T hs hT ha
    | cons_cons _ hs =>
      rename_i T
      obtain rfl : T = [] := List.length_eq_zero_iff.1 (by simpa using hT)
      have hav : a j < v := ha (j, v) (by simp)
      have h := Nat.le_zero.1 ((le_scan cores listed 1 fs rows c _).trans h.le)
      have key : (seen j rows).testBit (a j) = true ∨
          ∃ d ∈ cores ++ listed, Combo.within d ((j, a j) :: c) = true := by
        split_ifs at h with hm
        · left
          rw [hm, Nat.testBit_two_pow_sub_one]
          simpa using hav
        · obtain ⟨s', hs'⟩ := foldl_zero (fun s a => by
            split_ifs
            · exact le_rfl
            · exact Tally.le_note ..) _ s h (a j) (List.mem_range.2 hav)
          split_ifs at hs' with hb
          · exact Or.inl hb
          · exact Or.inr (Tally.note_zero hs')
      rcases key with hb | ⟨d, hd, hw⟩
      · rcases testBit_seen rows 0 hb with h0 | ⟨x, hx, he⟩
        · simp at h0
        · exact Or.inl ⟨x, hx, by simpa using he⟩
      · refine Or.inr ⟨d, hd, fun q hq => ?_⟩
        rcases List.mem_cons.1 (Combo.within_iff.1 hw q hq) with rfl | hq
        · exact Or.inr ⟨(j, v), by simp, rfl⟩
        · exact Or.inl hq
  | t + 2, (j, v) :: fs, rows, c, s, h, T, hs, hT, ha => by
    unfold scan at h
    cases hs with
    | cons _ hs => exact scan_sound a (t + 2) fs rows c _ h T hs hT ha
    | cons_cons _ hs =>
      rename_i T
      have hav : a j < v := ha (j, v) (by simp)
      have h := Nat.le_zero.1 ((le_scan cores listed (t + 2) fs rows c _).trans h.le)
      obtain ⟨s', hs'⟩ := foldl_zero (fun s a => le_scan cores listed (t + 1) fs _ _ s) _ s h
        (a j) (List.mem_range.2 hav)
      rcases scan_sound a (t + 1) fs _ _ s' hs' T hs (by simpa using hT)
        fun p hp => ha p (by simp [hp]) with ⟨x, hx, he⟩ | ⟨d, hd, hw⟩
      · rw [List.mem_filter, beq_iff_eq] at hx
        refine Or.inl ⟨x, hx.1, fun p hp => ?_⟩
        rcases List.mem_cons.1 hp with rfl | hp
        · exact hx.2
        · exact he p hp
      · refine Or.inr ⟨d, hd, fun q hq => ?_⟩
        rcases hw q hq with hq | ⟨p, hp, rfl⟩
        · rcases List.mem_cons.1 hq with rfl | hq
          · exact Or.inr ⟨(j, v), by simp, rfl⟩
          · exact Or.inl hq
        · exact Or.inr ⟨p, by simp [hp], rfl⟩

/-! ### What the check means -/

/-- Some test of `T` gives each factor `j` of `S` the level `a j`. -/
def Covers (T : List (Array ℕ)) (S : Finset ℕ) (a : ℕ → ℕ) : Prop :=
  ∃ x ∈ T, ∀ j ∈ S, x.getD j 0 = a j

/-- **A plan of permitted tests that has every possible combination of `t` levels**: each one that
some permitted test has. -/
def IsComplete (levels : Array ℕ) (forbidden : List Combo) (t : ℕ)
    (T : List (Array ℕ)) : Prop :=
  (∀ x ∈ T, permitted levels forbidden x = true) ∧
    ∀ S ⊆ range levels.size, #S = t → ∀ x, permitted levels forbidden x = true →
      Covers T S fun j => x.getD j 0

namespace Problem

variable {P : Problem}

/-- **Every test of the plan is permitted.** -/
theorem permitted_of_mem (h : P.checkRest = true) {x : Array ℕ} (hx : x ∈ P.tests) :
    permitted P.levels P.forbidden x = true := by
  simp only [checkRest, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1.1 x hx

/-- A permitted test has none of the combinations known to be impossible. -/
theorem not_core (h : P.checkRest = true) {x : Array ℕ}
    (hx : permitted P.levels P.forbidden x = true) {c : Combo} (hc : c ∈ P.cores) :
    c.inTest x = false := by
  simp only [checkRest, Bool.and_eq_true] at h
  simp only [permitted, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true'] at hx
  rw [cores, List.mem_append, List.mem_map] at hc
  rcases hc with hc | ⟨d, hd, rfl⟩
  · exact hx.2 c hc
  · exact impossibleOk_sound hx.1.2 _ _ hx.2 h.1.2 d hd

/-- **Every combination of levels of `t` factors** (the factors `S`, the level `a j` of each) **is
in a test, or in no permitted test at all, or holds one that the plan lists as not covered.** -/
theorem covered (h : P.checkRest = true) (hm : P.tally.missing = 0) {S : Finset ℕ}
    (hS : S ⊆ range P.levels.size) (ht : #S = P.strength) {a : ℕ → ℕ}
    (ha : ∀ j ∈ S, a j < P.levels.getD j 0) :
    Covers P.tests S a ∨
      (∀ x, permitted P.levels P.forbidden x = true → ¬ ∀ j ∈ S, x.getD j 0 = a j) ∨
        ∃ d ∈ P.notCovered, ∀ q ∈ d, q.1 ∈ S ∧ a q.1 = q.2 := by
  have hsub : (S.sort (· ≤ ·)).Sublist (List.range P.levels.size) := by
    refine List.sublist_of_subperm_of_pairwise (r := (· ≤ ·)) ?_ (S.pairwise_sort (· ≤ ·)) ?_
    · exact (S.sort_nodup (· ≤ ·)).subperm fun j hj => by
        simpa using hS ((S.mem_sort (· ≤ ·)).1 hj)
    · exact (List.pairwise_lt_range).imp fun h => h.le
  have hT := hsub.map fun j => (j, P.levels.getD j 0)
  rcases scan_sound a _ _ _ _ _ hm _ hT (by simpa using ht) (by simpa using ha) with
    ⟨x, hx, he⟩ | ⟨d, hd, hw⟩
  · exact Or.inl ⟨x, hx, by simpa using he⟩
  · have hw : ∀ q ∈ d, q.1 ∈ S ∧ a q.1 = q.2 := by
      intro q hq
      rcases hw q hq with hq | ⟨p, hp, rfl⟩
      · simp at hq
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
        exact ⟨(S.mem_sort (· ≤ ·)).1 hj, rfl⟩
    rcases List.mem_append.1 hd with hd | hd
    · refine Or.inr (Or.inl fun x hx hh => ?_)
      have := not_core h hx hd
      rw [← Bool.not_eq_true, Combo.inTest_iff] at this
      exact this fun q hq => by rw [hh q.1 (hw q hq).1, (hw q hq).2]
    · exact Or.inr (Or.inr ⟨d, hd, hw⟩)

/-- **A plan that lists nothing as not covered has every possible combination.** -/
theorem isComplete (h : P.checkRest = true) (hm : P.tally.missing = 0) (h0 : P.notCovered = []) :
    IsComplete P.levels P.forbidden P.strength P.tests := by
  refine ⟨fun x hx => permitted_of_mem h hx, fun S hS ht x hx => ?_⟩
  have hx' := hx
  simp only [permitted, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hx'
  rcases covered h hm hS ht (a := fun j => x.getD j 0)
    (fun j hj => hx'.1.2 j (by simpa using hS hj)) with h | h | ⟨d, hd, -⟩
  · exact h
  · exact absurd (fun j _ => rfl) (h x hx)
  · simp [h0] at hd

theorem mem_distinct {α : Type} [BEq α] [LawfulBEq α] {a : α} :
    ∀ l : List α, a ∈ distinct l → a ∈ l
  | [], h => h
  | b :: l, h => by
    simp only [distinct] at h
    split_ifs at h with hb
    · exact List.mem_cons_of_mem _ (mem_distinct l h)
    · rcases List.mem_cons.1 h with rfl | h
      · simp
      · exact List.mem_cons_of_mem _ (mem_distinct l h)

theorem nodup_distinct {α : Type} [BEq α] [LawfulBEq α] : ∀ l : List α, (distinct l).Nodup
  | [] => List.nodup_nil
  | b :: l => by
    simp only [distinct]
    split_ifs with hb
    · exact nodup_distinct l
    · exact List.nodup_cons.2 ⟨by simpa using hb, nodup_distinct l⟩

/-- **A lower bound on the number of tests**: every plan of permitted tests that has all the
possible combinations of `t` levels has at least `n` tests, because the combinations of the factors
`F` that this plan shows to be possible need one test each. -/
theorem le_length (h : P.checkRest = true) {F : List ℕ} {n : ℕ}
    (hb : P.atLeast = some (F, n)) {T : List (Array ℕ)}
    (hT : IsComplete P.levels P.forbidden P.strength T) : n ≤ T.length := by
  have h0 := h
  simp only [checkRest, Bool.and_eq_true] at h
  have h1 : P.boundOk F n = true := by simpa [hb] using h.2
  simp only [boundOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h1
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h1
  refine h4.trans ?_
  have hs : distinct (P.tests.map (project F)) ⊆ T.map (project F) := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (mem_distinct _ hp)
    obtain ⟨y, hy, he⟩ := hT.2 F.toFinset (fun j hj => by simpa using h3 j (by simpa using hj))
      (by rw [List.toFinset_card_of_nodup h2, h1]) x (permitted_of_mem h0 hx)
    refine List.mem_map.2 ⟨y, hy, ?_⟩
    exact List.map_congr_left fun j hj => he j (by simpa using hj)
  simpa using ((nodup_distinct _).subperm hs).length_le

end Problem

end Covering

end Englib
