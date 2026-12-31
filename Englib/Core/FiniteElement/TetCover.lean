/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FiniteElement.TetCover.Defs
public import Englib.Core.FiniteElement.Tet
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Tetrahedra that do not overlap

A mesh of tetrahedra describes a solid: the union of its tetrahedra. Sums of integrals over the
tetrahedra are integrals over that solid only if no two of them overlap. This module gives an
exact check of that, with a proof.

The check: for every pair of tetrahedra, a plane has one of them on one side and the other on the
other side (both may touch the plane). The planes tried are those of the boxes around the two,
those through their faces, and those along an edge of each. Then two tetrahedra meet at most on a
plane, which has no volume (`inter_null`), and the integral over the solid is the sum of the
integrals over the tetrahedra (`integral_union`).

A second check looks for hidden cracks: two faces on the surface that lie on each other. This
happens when two parts were meshed one by one and their faces do not match; the mesh then has a
cut where the solid has none.

Both run on a grid, so that only tetrahedra close to each other are compared.

## Main definitions

* `HyperTet.Mesh.sepOk`: every pair of tetrahedra is separated by a plane.
* `HyperTet.Mesh.crackOk`: no two faces on the surface lie on each other.
* `HyperTet.Mesh.coverOk`: both checks, as checkers run them (on a grid, on several cores).
* `HyperTet.Mesh.region`: the union of the tetrahedra.

## Main statements

* `HyperTet.Mesh.sepOk_of_coverOk`, `HyperTet.Mesh.crackOk_of_coverOk`: the fast check proves the
  two all-pairs ones.
* `HyperTet.Mesh.inter_null`: **two tetrahedra of the mesh meet on a set of zero volume**.
* `HyperTet.Mesh.integral_union`: **the integral over the solid is the sum over the tetrahedra**.

## Summary

- Contents: tetrahedra that do not overlap
- Results: **if a plane separates each pair of tetrahedra, the integral over the solid is the sum
  over the tetrahedra**
-/

@[expose] public section

open Set MeasureTheory

namespace Englib

namespace HyperTet

open DivTet PolyTet

namespace Mesh

variable (M : Mesh)

/-- The solid: the union of the tetrahedra. -/
noncomputable def region : Set P3 := ⋃ k ∈ Finset.range M.n, M.T k

/-- Area on the plane is a Haar measure (needed to see through `volume = volume.prod volume`). -/
local instance : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- Volume in space is a Haar measure. -/
local instance : Measure.IsAddHaarMeasure (volume : Measure P3) :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- The dot product with `N`, as a linear map. -/
noncomputable def dotL (N : Pt) : P3 →ₗ[ℝ] ℝ :=
  (N.1 : ℝ) • LinearMap.fst ℝ ℝ (ℝ × ℝ) +
    ((N.2.1 : ℝ) • (LinearMap.fst ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ)) +
      (N.2.2 : ℝ) • (LinearMap.snd ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ)))

lemma dotL_apply (N : Pt) (z : P3) : dotL N z = N.1 * z.1 + (N.2.1 * z.2.1 + N.2.2 * z.2.2) := by
  simp [dotL]

lemma dotL_pt (N z : Pt) : dotL N (pt z) = (dotQ N z : ℝ) := by
  rw [dotL_apply]; simp only [pt, dotQ]; push_cast; ring

/-- **A plane has no volume.** -/
lemma null_plane {N : Pt} (hN : N.1 ≠ 0 ∨ N.2.1 ≠ 0 ∨ N.2.2 ≠ 0) (c : ℝ) :
    volume {z : P3 | dotL N z = c} = 0 := by
  rcases Set.eq_empty_or_nonempty {z : P3 | dotL N z = c} with h | ⟨z0, h0⟩
  · rw [h]; exact measure_empty
  · have hk : LinearMap.ker (dotL N) ≠ ⊤ := by
      intro ht
      have hz := LinearMap.ker_eq_top.1 ht
      have h1 := congrArg (fun f : P3 →ₗ[ℝ] ℝ => f (1, (0, 0))) hz
      have h2 := congrArg (fun f : P3 →ₗ[ℝ] ℝ => f (0, (1, 0))) hz
      have h3 := congrArg (fun f : P3 →ₗ[ℝ] ℝ => f (0, (0, 1))) hz
      simp only [dotL_apply, LinearMap.zero_apply, mul_one, mul_zero, add_zero, zero_add,
        Rat.cast_eq_zero] at h1 h2 h3
      rcases hN with h | h | h
      · exact h h1
      · exact h h2
      · exact h h3
    have hs := Measure.addHaar_submodule (volume : Measure P3) _ hk
    have e : {z : P3 | dotL N z = c} =
        (fun z => -z0 + z) ⁻¹' (LinearMap.ker (dotL N) : Set P3) := by
      ext z
      have h0' : dotL N z0 = c := h0
      simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, map_add, map_neg,
        h0']
      constructor <;> intro h <;> linarith
    rw [e, measure_preimage_add, hs]

/-- A linear function that is at least `c` at the four corners is so on the tetrahedron. -/
lemma le_on_tet {f : P3 →ₗ[ℝ] ℝ} {c : ℝ} {P0 P1 P2 Q3 : P3} (h0 : c ≤ f P0) (h1 : c ≤ f P1)
    (h2 : c ≤ f P2) (h3 : c ≤ f Q3) {z : P3} (hz : z ∈ tet P0 P1 P2 Q3) : c ≤ f z := by
  obtain ⟨q, ⟨a, b, d, s⟩, rfl⟩ := hz
  have e : f (phi P0 P1 P2 Q3 q) = (1 - q.1 - q.2.1 - q.2.2) * f P0 + q.1 * f P1 +
      q.2.1 * f P2 + q.2.2 * f Q3 := by
    rw [phi, L_apply]; simp only [map_add, map_smul, map_sub, smul_eq_mul]; ring
  rw [e]
  have r : 0 ≤ 1 - q.1 - q.2.1 - q.2.2 := by linarith
  have := mul_le_mul_of_nonneg_left h0 r
  have := mul_le_mul_of_nonneg_left h1 a
  have := mul_le_mul_of_nonneg_left h2 b
  have := mul_le_mul_of_nonneg_left h3 d
  nlinarith

lemma loOf_le (g : Pt → ℚ) (k : ℕ) : M.loOf g k ≤ g (M.p k 0) ∧ M.loOf g k ≤ g (M.p k 1) ∧
    M.loOf g k ≤ g (M.p k 2) ∧ M.loOf g k ≤ g (M.p k 3) := by
  unfold loOf Shape.loOf
  exact ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩

lemma le_hiOf (g : Pt → ℚ) (k : ℕ) : g (M.p k 0) ≤ M.hiOf g k ∧ g (M.p k 1) ≤ M.hiOf g k ∧
    g (M.p k 2) ≤ M.hiOf g k ∧ g (M.p k 3) ≤ M.hiOf g k := by
  unfold hiOf Shape.hiOf
  exact ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
    (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩

lemma lo_le_hi (g : Pt → ℚ) (k : ℕ) : M.loOf g k ≤ M.hiOf g k :=
  (M.loOf_le g k).1.trans (M.le_hiOf g k).1

/-- If a plane perpendicular to `N` separates two tetrahedra, they meet on a set of zero
volume. -/
lemma inter_null_of_sepDir {N : Pt} {k k' : ℕ}
    (h : Shape.sepDir N (M.shape k) (M.shape k') = true) :
    volume (M.T k ∩ M.T k') = 0 := by
  simp only [Shape.sepDir, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
    decide_eq_true_eq] at h
  obtain ⟨hN, hs⟩ := h
  change M.hiOf (dotQ N) k' ≤ M.loOf (dotQ N) k at hs
  have hN' : N.1 ≠ 0 ∨ N.2.1 ≠ 0 ∨ N.2.2 ≠ 0 := by tauto
  refine measure_mono_null (fun z hz => ?_) (null_plane hN' (M.hiOf (dotQ N) k' : ℝ))
  obtain ⟨a0, a1, a2, a3⟩ := M.loOf_le (dotQ N) k
  obtain ⟨b0, b1, b2, b3⟩ := M.le_hiOf (dotQ N) k'
  have up : (M.hiOf (dotQ N) k' : ℝ) ≤ dotL N z := by
    refine le_on_tet ?_ ?_ ?_ ?_ hz.1 <;> rw [dotL_pt] <;> norm_cast
    exacts [hs.trans a0, hs.trans a1, hs.trans a2, hs.trans a3]
  have down : -(M.hiOf (dotQ N) k' : ℝ) ≤ (-dotL N) z := by
    refine le_on_tet ?_ ?_ ?_ ?_ hz.2 <;> rw [LinearMap.neg_apply, dotL_pt, neg_le_neg_iff] <;>
      norm_cast
  rw [LinearMap.neg_apply, neg_le_neg_iff] at down
  exact le_antisymm down up

/-- The direction of coordinate `j`. -/
def dir (j : Fin 3) : Pt := if j = 0 then (1, 0, 0) else if j = 1 then (0, 1, 0) else (0, 0, 1)

lemma dotQ_dir (j : Fin 3) : dotQ (dir j) = coord j := by
  funext z; fin_cases j <;> simp [dotQ, dir, coord]

lemma inter_null_of_box {j : Fin 3} {k k' : ℕ}
    (h : M.hiOf (coord j) k' ≤ M.loOf (coord j) k) : volume (M.T k ∩ M.T k') = 0 := by
  refine M.inter_null_of_sepDir (N := dir j) ?_
  simp only [Shape.sepDir, dotQ_dir, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by fin_cases j <;> simp [dir], h⟩

/-- If tetrahedra `k` and `k'` pass `sep`, they meet on a set of zero volume. -/
lemma inter_null_of_sep {k k' : ℕ} (h : M.sep k k' = true) : volume (M.T k ∩ M.T k') = 0 := by
  simp only [sep, Shape.sep, Bool.or_eq_true, Shape.boxSep,
    List.any_eq_true, decide_eq_true_eq] at h
  rcases h with ((⟨j, _, h | h⟩ | ⟨i, _, h⟩) | ⟨i, _, h⟩) | ⟨e, _, e', _, h | h⟩
  · rw [inter_comm]; exact M.inter_null_of_box h
  · exact M.inter_null_of_box h
  · exact M.inter_null_of_sepDir h
  · exact M.inter_null_of_sepDir h
  · exact M.inter_null_of_sepDir h
  · exact M.inter_null_of_sepDir h

/-- **Two tetrahedra of the mesh meet on a set of zero volume**, when `sepOk` holds. -/
theorem inter_null (h : M.sepOk = true) {k k' : ℕ} (hk : k < M.n) (hk' : k' < M.n)
    (hne : k ≠ k') : volume (M.T k ∩ M.T k') = 0 := by
  simp only [sepOk, List.all_eq_true, List.mem_range] at h
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [inter_comm]; exact M.inter_null_of_sep (h k' hk' k hlt)
  · exact M.inter_null_of_sep (h k hk k' hlt)

/-- **The integral over the solid is the sum of the integrals over the tetrahedra**, when no two
of them overlap (`sepOk`), for any `f` integrable on each one. -/
theorem integral_union (h : M.sepOk = true) {f : P3 → ℝ}
    (hf : ∀ k < M.n, IntegrableOn f (M.T k)) :
    ∫ z in M.region, f z = ∑ k ∈ Finset.range M.n, ∫ z in M.T k, f z := by
  have key : ∀ m ≤ M.n, ∫ z in ⋃ k ∈ Finset.range m, M.T k, f z =
      ∑ k ∈ Finset.range m, ∫ z in M.T k, f z := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ← ih (by omega), Finset.range_add_one, Finset.set_biUnion_insert,
        union_comm]
      refine setIntegral_union₀ ?_ (M.T_meas m).nullMeasurableSet ?_ (hf m (by omega))
      · refine AEDisjoint.symm (measure_mono_null (fun z hz => ?_)
          ((measure_biUnion_null_iff (Finset.range m).countable_toSet).2 fun k hk =>
            M.inter_null h (k := m) (k' := k) (by omega)
              (by simp at hk; omega) (by simp at hk; omega)))
        obtain ⟨h2, h1⟩ := hz
        simp only [mem_iUnion] at h1 ⊢
        obtain ⟨k, hk, hz⟩ := h1
        exact ⟨k, hk, h2, hz⟩
      · refine integrableOn_finset_iUnion.2 fun k hk => hf k ?_
        simp at hk; omega
  exact key M.n le_rfl

/-! ### The fast check proves the all-pairs ones -/

lemma cellLe_total (e f : Entry) : (cellLe e f || cellLe f e) = true := by
  simp only [cellLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

lemma cellLe_trans (e f g : Entry) (h1 : cellLe e f = true) (h2 : cellLe f g = true) :
    cellLe e g = true := by
  simp only [cellLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *
  omega

lemma cellLe_squeeze {e f g : Entry} (h1 : cellLe e f = true) (h2 : cellLe f g = true)
    (h : e.1 = g.1) : f.1 = e.1 := by
  simp only [cellLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
  have a := congrArg Prod.fst h
  have b : e.1.2.1 = g.1.2.1 := congrArg (fun c : Cell => c.2.1) h
  have c : e.1.2.2 = g.1.2.2 := congrArg (fun c : Cell => c.2.2) h
  ext <;> omega

/-- The pair of two entries, larger number first. -/
def pairOf (e f : Entry) : ℕ × ℕ := (max e.2.2 f.2.2, min e.2.2 f.2.2)

lemma mem_fold {e : Entry} {x : ℕ × ℕ} : ∀ (l : List Entry) (acc : List (ℕ × ℕ)),
    (x ∈ acc ∨ ∃ f ∈ l, home e.2.1 f.2.1 = e.1 ∧ x = pairOf e f) →
    x ∈ l.foldl (fun acc f => if home e.2.1 f.2.1 == e.1 then
      (max e.2.2 f.2.2, min e.2.2 f.2.2) :: acc else acc) acc
  | [], acc, h => by simpa using h
  | g :: l, acc, h => by
    rw [List.foldl_cons]
    refine mem_fold l _ ?_
    rcases h with h | ⟨f, hf, hh, hx⟩
    · left; split_ifs
      · exact List.mem_cons_of_mem _ h
      · exact h
    · rcases List.mem_cons.1 hf with rfl | hf
      · left; rw [ite_eq_left (by simpa using hh), hx]; exact List.mem_cons_self
      · exact Or.inr ⟨f, hf, hh, hx⟩

lemma mem_pairs_acc {x : ℕ × ℕ} : ∀ (l : List Entry) (acc : List (ℕ × ℕ)), x ∈ acc →
    x ∈ pairs l acc
  | [], _, h => h
  | _ :: rest, _, h => mem_pairs_acc rest _ (mem_fold _ _ (Or.inl h))

/-- Two entries of a sorted list in the same cell, the first one that their boxes have in common:
their pair is listed. -/
lemma mem_pairs : ∀ {l : List Entry} {acc : List (ℕ × ℕ)}, l.Pairwise (fun e f => cellLe e f) →
    l.Pairwise (fun e f => e.1 = f.1 → home e.2.1 f.2.1 = e.1 → pairOf e f ∈ pairs l acc)
  | [], _, _ => List.Pairwise.nil
  | e :: rest, acc, hs => by
    rw [List.pairwise_cons] at hs ⊢
    refine ⟨fun f hf hef hh => ?_, mem_pairs hs.2⟩
    rw [pairs]
    refine mem_pairs_acc rest _ (mem_fold _ _ (Or.inr ⟨f, ?_, hh, rfl⟩))
    by_contra hin
    have hsplit := List.takeWhile_append_dropWhile (p := fun f => f.1 == e.1) (l := rest)
    have hf' : f ∈ rest.dropWhile fun f => f.1 == e.1 := by
      rw [← hsplit, List.mem_append] at hf
      exact hf.resolve_left hin
    obtain ⟨c, t, hct⟩ : ∃ c t, rest.dropWhile (fun f => f.1 == e.1) = c :: t := by
      cases hd : rest.dropWhile (fun f => f.1 == e.1) with
      | nil => rw [hd] at hf'; simp at hf'
      | cons c t => exact ⟨c, t, rfl⟩
    have hc : c.1 ≠ e.1 := by
      have := List.head_dropWhile_not (fun f => f.1 == e.1) (l := rest) (by rw [hct]; simp)
      simpa [hct] using this
    have hec : cellLe e c = true := hs.1 c (by rw [← hsplit, hct]; simp)
    have hsorted := hs.2
    rw [← hsplit, hct, List.pairwise_append, List.pairwise_cons] at hsorted
    rw [hct, List.mem_cons] at hf'
    rcases hf' with rfl | hft
    · exact hc hef.symm
    · exact hc (cellLe_squeeze hec (hsorted.2.1.1 f hft) hef)
termination_by l => l.length

lemma mem_span {a b x : ℤ} (h1 : a ≤ x) (h2 : x ≤ b) : x ∈ span a b := by
  refine List.mem_map.2 ⟨(x - a).toNat, ?_, ?_⟩
  · rw [List.mem_range]; omega
  · omega

lemma stepOf_mono {h a b : ℚ} (hh : 0 < h) (hab : a ≤ b) : stepOf h a ≤ stepOf h b :=
  Int.floor_mono (div_le_div_of_nonneg_right hab hh.le)

/-- Two boxes that touch or overlap: the first cell they have in common is a cell of both. -/
lemma mem_home {h : ℚ} (hh : 0 < h) {k k' : ℕ}
    (hb : ∀ j, M.loOf (coord j) k' ≤ M.hiOf (coord j) k) :
    (home (M.loCell h k) (M.loCell h k'), M.loCell h k, k) ∈ M.entriesOf h k := by
  have m : ∀ j, max (stepOf h (M.loOf (coord j) k)) (stepOf h (M.loOf (coord j) k')) ≤
      stepOf h (M.hiOf (coord j) k) := fun j =>
    max_le (stepOf_mono hh (M.lo_le_hi _ _)) (stepOf_mono hh (hb j))
  unfold entriesOf
  refine List.mem_flatMap.2 ⟨_, mem_span (le_max_left _ _) (m 0), List.mem_flatMap.2 ⟨_,
    mem_span (le_max_left _ _) (m 1), List.mem_map.2 ⟨_, mem_span (le_max_left _ _) (m 2), rfl⟩⟩⟩

lemma home_comm (a b : Cell) : home a b = home b a := by simp [home, max_comm]

lemma coverGrid_eq (h : ℚ) : M.coverGrid h =
    (decide (0 < h) && (pairs (M.gridEntries h) []).all M.pairOk) := by
  have e : ∀ k, (if h : k < ((List.range M.n).map M.shape).toArray.size then
      ((List.range M.n).map M.shape).toArray[k] else M.shape k) = M.shape k := fun k => by
    split_ifs <;> simp
  simp only [coverGrid, Par.all_eq, List.all_map, e]
  rfl

/-- The grid check, for two tetrahedra whose boxes touch or overlap. -/
lemma pairOk_of_grid {h : ℚ} (hg : M.coverGrid h = true) {k k' : ℕ} (hk : k < M.n) (hk' : k' < k)
    (hb : ∀ j, M.loOf (coord j) k' ≤ M.hiOf (coord j) k ∧
      M.loOf (coord j) k ≤ M.hiOf (coord j) k') : M.pairOk (k, k') = true := by
  simp only [coverGrid_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hg
  obtain ⟨hh, hg⟩ := hg
  have hsorted : (M.gridEntries h).Pairwise (fun e f => cellLe e f) :=
    List.pairwise_mergeSort (le := cellLe) cellLe_trans cellLe_total _
  have hp := mem_pairs (acc := []) hsorted
  have : Std.Symm (fun e f : Entry => e.1 = f.1 → home e.2.1 f.2.1 = e.1 →
      pairOf e f ∈ pairs (M.gridEntries h) []) :=
    ⟨fun e f H he hm => by
      have := H he.symm (by rw [home_comm, hm, he])
      simpa only [pairOf, max_comm, min_comm] using this⟩
  have mem : ∀ {j : ℕ} {e : Entry}, j < M.n → e ∈ M.entriesOf h j → e ∈ M.gridEntries h :=
    fun hj he => by
      simp only [gridEntries, List.mem_mergeSort, List.mem_flatMap, List.mem_range]
      exact ⟨_, hj, he⟩
  have m1 := mem hk (M.mem_home hh fun j => (hb j).1)
  have m2 := mem (hk'.trans hk) (M.mem_home hh (k := k') (k' := k) fun j => (hb j).2)
  rw [home_comm] at m2
  have hne : (home (M.loCell h k) (M.loCell h k'), M.loCell h k, k) ≠
      (home (M.loCell h k) (M.loCell h k'), M.loCell h k', k') := fun he => by
    have := congrArg (fun e : Entry => e.2.2) he
    simp only at this; omega
  have := hg _ (hp.forall m1 m2 hne rfl rfl)
  simpa only [pairOf, max_eq_left hk'.le, min_eq_right hk'.le] using this

lemma far_or (k k' : ℕ) : Shape.boxFar (M.shape k) (M.shape k') = true ∨
    ∀ j, M.loOf (coord j) k' ≤ M.hiOf (coord j) k ∧
    M.loOf (coord j) k ≤ M.hiOf (coord j) k' := by
  by_cases h : Shape.boxFar (M.shape k) (M.shape k') = true
  · exact Or.inl h
  · right
    simp only [Shape.boxFar, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq, not_exists,
      not_and,
      not_or, not_lt] at h
    exact fun j => h j (by fin_cases j <;> simp)

/-- **The fast check proves that no two tetrahedra overlap.** -/
theorem sepOk_of_coverOk (h : M.coverOk = true) : M.sepOk = true := by
  simp only [sepOk, List.all_eq_true, List.mem_range]
  intro k hk k' hk'
  rcases M.far_or k k' with hf | hb
  · have : Shape.boxSep (M.shape k) (M.shape k') = true := by
      simp only [Shape.boxFar, Shape.boxSep, List.any_eq_true, Bool.or_eq_true,
        decide_eq_true_eq] at hf ⊢
      obtain ⟨j, hj, h | h⟩ := hf
      · exact ⟨j, hj, Or.inl h.le⟩
      · exact ⟨j, hj, Or.inr h.le⟩
    simp [sep, Shape.sep, this]
  · have := M.pairOk_of_grid h hk hk' hb
    simp only [pairOk, Bool.and_eq_true] at this
    exact this.1

/-- **The fast check proves that there is no hidden crack.** -/
theorem crackOk_of_coverOk (h : M.coverOk = true) : M.crackOk = true := by
  simp only [crackOk, List.all_eq_true, List.mem_range]
  intro k hk k' hk'
  rcases M.far_or k k' with hf | hb
  · simp [apart, Shape.apart, hf]
  · have := M.pairOk_of_grid h hk hk' hb
    simp only [pairOk, Bool.and_eq_true] at this
    exact this.2

end Mesh

end HyperTet

end Englib
