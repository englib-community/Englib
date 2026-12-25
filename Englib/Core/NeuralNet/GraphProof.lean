/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Float.Error
public import Englib.Core.NeuralNet.Farkas
public import Englib.Core.NeuralNet.Graph
public import Englib.Core.NeuralNet.GraphProof.Defs

/-!
# Properties of network graphs proved by case splits and backward bounds

`Englib.Core.NeuralNet.Farkas` proves linear properties of dense ReLU networks by a tree of case
splits with backward linear bounds. This module does it for network graphs
(`Englib.Core.NeuralNet.Graph`): convolutions, batch normalisations, residual connections, max
pooling, leaky ReLUs, and the smooth activations. The network has its value over the real numbers,
and the input is any real vector of the box.

**The method.** A linear form in the output is carried back, operation by operation, to the input
(`goBack`): it stays a lower bound at each step, for the coefficients that each node has gathered.
- An affine map gives its rows; a sum passes its coefficients to both terms.
- A leaky ReLU `f` (the ReLU has slope 0): `A f(z) ≥ d z + k` on the interval of `z`, for **any**
  slope `d` and the best constant `k` (`leakyConst_le`).
- A maximum with a coefficient at least 0 is at least one of its entries; with one below 0 it is at
  most the greatest upper end, or the entry that dominates the others.
- The sigmoid, tanh and softmax use the box of their output.
The tree narrows the boxes: by a split on an entry of a node, and by `ranges`, which bounds the
entries that matter by the same method.

## Main definitions

* `GraphProof.tabV`: the value of a linear form in the entries of the nodes.
* `GraphProof.Holds`: a claim of `any` holds for a real input and output.

## Main statements

* `GraphProof.goBack_le`: **going back gives a lower bound**, whatever the slopes.
* `GraphProof.sound_all`: **if the check passes, every real input of the box meets every claim**.
* `GraphProof.sound_any`: the same for at least one of several claims.

## Tags

neural network, convolution, residual network, max pooling, bound propagation, branch and bound

## Summary

- Contents: linear properties of network graphs (convolutions, residual connections, pooling),
  proved by case splits and backward linear bounds
- Results: **a passing check proves the property for every real input of the box**
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace GraphProof

open Farkas (AnyClaim)
open Finset

/-! ### Linear forms -/

/-- `Σ_j A_j x_j`. -/
noncomputable def rowV (A : Array ℚ) (x : Array ℝ) : ℝ :=
  ∑ j ∈ range A.size, ((at0 A j : ℚ) : ℝ) * at0 x j

/-- `Σ_t A_t x_(j + t)` over a list. -/
noncomputable def rowL : ℕ → List ℚ → Array ℝ → ℝ
  | _, [], _ => 0
  | j, A :: As, x => (A : ℝ) * at0 x j + rowL (j + 1) As x

/-- **The value of a linear form** in the entries of the nodes. -/
noncomputable def tabV (T : Table) (vals : Array (Array ℝ)) : ℝ :=
  ∑ i ∈ range T.size, rowV (T.getD i #[]) (node vals i)

/-- Every node lies in its box. -/
def Inv (bs : Boxes) (vals : Array (Array ℝ)) : Prop :=
  ∀ i, BoxA (nodeB bs i).1 (nodeB bs i).2 (node vals i)

lemma at0_out {α : Type} [Zero α] {x : Array α} {j : ℕ} (h : x.size ≤ j) : at0 x j = 0 := by
  rw [at0_eq, dite_eq_right_of_eq_false (eq_false (by omega))]

/-- A sum over a longer range is the same. -/
lemma rowV_eq {A : Array ℚ} {n : ℕ} (h : A.size ≤ n) (x : Array ℝ) :
    rowV A x = ∑ j ∈ range n, ((at0 A j : ℚ) : ℝ) * at0 x j := by
  unfold rowV
  refine sum_subset (range_mono h) fun j _ hj => ?_
  rw [at0_out (x := A) (by simpa using hj)]; simp

lemma rowL_eq : ∀ (As : List ℚ) (j : ℕ) (x : Array ℝ),
    rowL j As x = ∑ t ∈ range As.length, (As.getD t 0 : ℝ) * at0 x (j + t)
  | [], _, _ => by simp [rowL]
  | A :: As, j, x => by
    rw [rowL, rowL_eq As, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun t _ => by rw [show j + 1 + t = j + (t + 1) by ring]

lemma rowL_toList (A : Array ℚ) (x : Array ℝ) : rowL 0 A.toList x = rowV A x := by
  rw [rowL_eq, rowV, Array.length_toList]
  refine sum_congr rfl fun t _ => ?_
  rw [Nat.zero_add]
  congr 2
  simp [at0, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

lemma rowV_empty (x : Array ℝ) : rowV #[] x = 0 := by simp [rowV]

lemma rowV_zeros (n : ℕ) (x : Array ℝ) : rowV (Array.replicate n 0) x = 0 := by
  refine sum_eq_zero fun j hj => ?_
  rw [at0_eq]
  split_ifs <;> simp

lemma bump_size (A : Array ℚ) (j : ℕ) (v : ℚ) : (bump A j v).size = A.size := by simp [bump]

lemma rowV_bump {A : Array ℚ} {x : Array ℝ} (h : x.size ≤ A.size) (j : ℕ) (v : ℚ) :
    rowV (bump A j v) x = rowV A x + v * at0 x j := by
  unfold rowV
  rw [bump_size]
  by_cases hj : j < A.size
  · have hk : ∀ k ∈ range A.size, ((at0 (bump A j v) k : ℚ) : ℝ) * at0 x k =
        ((at0 A k : ℚ) : ℝ) * at0 x k + if k = j then (v : ℝ) * at0 x j else 0 := by
      intro k hk
      have hk' := mem_range.1 hk
      rw [at0_eq, at0_eq A]
      simp only [bump_size, hk', dite_true]
      simp only [bump, Array.getElem_modify]
      split_ifs with h1 h2 h2
      · subst h1; push_cast; ring
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · ring
    rw [sum_congr rfl hk, sum_add_distrib, sum_ite_eq' (range A.size) j, ite_eq_left (by simpa)]
  · have hx : at0 x j = 0 := at0_out (by omega)
    have hb : bump A j v = A := by
      unfold bump
      ext k h1 h2
      · simp
      · rw [Array.getElem_modify, ite_eq_right]
        rintro rfl; exact hj h2
    rw [hb, hx, mul_zero, add_zero]

lemma rowV_addArr (A B : Array ℚ) (x : Array ℝ) :
    rowV (addArr A B) x = rowV A x + rowV B x := by
  by_cases hA : A.isEmpty
  · rw [addArr, ite_eq_left hA, Array.isEmpty_iff.1 hA, rowV_empty, zero_add]
  rw [rowV_eq (le_max_left A.size B.size), rowV_eq (le_max_right A.size B.size), rowV,
    ← sum_add_distrib]
  have hs : (addArr A B).size = max A.size B.size := by simp [addArr, hA]
  rw [hs]
  refine sum_congr rfl fun j hj => ?_
  rw [addArr, ite_eq_right hA, at0_rangeMap, ite_eq_left (mem_range.1 hj)]
  push_cast; ring

/-! ### Tables -/

lemma getD_addTo (T : Table) (s : ℕ) (v : Array ℚ) (k : ℕ) :
    (addTo T s v).getD k #[] = if k = s ∧ s < T.size then addArr (T.getD s #[]) v
      else T.getD k #[] := by
  simp only [addTo, Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases hk : s = k
  · subst hk
    by_cases hs : s < T.size
    · simp [hs]
    · simp [hs]
  · have : ¬ k = s := fun h => hk h.symm
    simp [hk, this]

lemma addTo_size (T : Table) (s : ℕ) (v : Array ℚ) : (addTo T s v).size = T.size := by
  simp [addTo]

lemma tabV_addTo {T : Table} {s : ℕ} (hs : s < T.size) (v : Array ℚ) (vals : Array (Array ℝ)) :
    tabV (addTo T s v) vals = tabV T vals + rowV v (node vals s) := by
  unfold tabV
  rw [addTo_size]
  have hk : ∀ k ∈ range T.size, rowV ((addTo T s v).getD k #[]) (node vals k) =
      rowV (T.getD k #[]) (node vals k) + if k = s then rowV v (node vals s) else 0 := by
    intro k _
    rw [getD_addTo]
    by_cases h : k = s
    · subst h; simp [hs, rowV_addArr]
    · simp [h]
  rw [sum_congr rfl hk, sum_add_distrib, sum_ite_eq' (range T.size) s, ite_eq_left (by simpa)]

lemma getD_clear (T : Table) (i k : ℕ) :
    (T.setIfInBounds i #[]).getD k #[] = if k = i then #[] else T.getD k #[] := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : i = k
  · subst h
    by_cases hi : i < T.size <;> simp [hi]
  · have : ¬ k = i := fun h' => h h'.symm
    simp [h, this]

lemma tabV_clear (T : Table) (i : ℕ) (vals : Array (Array ℝ)) :
    tabV T vals = tabV (T.setIfInBounds i #[]) vals + rowV (T.getD i #[]) (node vals i) := by
  unfold tabV
  rw [Array.size_setIfInBounds]
  by_cases hi : i < T.size
  · have hk : ∀ k ∈ range T.size, rowV (T.getD k #[]) (node vals k) =
        rowV ((T.setIfInBounds i #[]).getD k #[]) (node vals k) +
          if k = i then rowV (T.getD i #[]) (node vals i) else 0 := by
      intro k _
      rw [getD_clear]
      by_cases h : k = i
      · subst h; simp [rowV_empty]
      · simp [h]
    rw [sum_congr rfl hk, sum_add_distrib, sum_ite_eq' (range T.size) i, ite_eq_left (by simpa)]
  · have : T.getD i #[] = #[] := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega : T.size ≤ i)]
    rw [this, rowV_empty, add_zero]
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.1 hk
    rw [getD_clear, ite_eq_right (by omega)]

/-! ### One operation back -/

/-- `Σ_j A_j x_j` for integers. -/
noncomputable def rowI (A : Array ℤ) (x : Array ℝ) : ℝ :=
  ∑ j ∈ range A.size, ((at0 A j : ℤ) : ℝ) * at0 x j

lemma rowI_modify {A : Array ℤ} {x : Array ℝ} (h : x.size ≤ A.size) (j : ℕ) (v : ℤ) :
    rowI (A.modify j (· + v)) x = rowI A x + v * at0 x j := by
  unfold rowI
  rw [Array.size_modify]
  by_cases hj : j < A.size
  · have hk : ∀ k ∈ range A.size, ((at0 (A.modify j (· + v)) k : ℤ) : ℝ) * at0 x k =
        ((at0 A k : ℤ) : ℝ) * at0 x k + if k = j then (v : ℝ) * at0 x j else 0 := by
      intro k hk
      have hk' := mem_range.1 hk
      rw [at0_eq, at0_eq A]
      simp only [Array.size_modify, hk', dite_true, Array.getElem_modify]
      split_ifs with h1 h2 h2
      · subst h1; push_cast; ring
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · ring
    rw [sum_congr rfl hk, sum_add_distrib, sum_ite_eq' (range A.size) j, ite_eq_left (by simpa)]
  · have hb : A.modify j (· + v) = A := by
      ext k h1 h2
      · simp
      · rw [Array.getElem_modify, ite_eq_right]
        rintro rfl; exact hj h2
    rw [hb, at0_out (x := x) (by omega), mul_zero, add_zero]

/-- `Σ w x_j` over a sparse row of integers. -/
noncomputable def sdotI (row : List (ℕ × ℤ)) (x : Array ℝ) : ℝ :=
  (row.map fun p => (p.2 : ℝ) * at0 x p.1).sum

lemma rowAdd_spec (d : ℤ) (row : Array (ℕ × ℤ)) {x : Array ℝ} {acc : Array ℤ}
    (h : x.size ≤ acc.size) : (rowAdd d row acc).size = acc.size ∧
      rowI (rowAdd d row acc) x = rowI acc x + d * sdotI row.toList x := by
  unfold rowAdd
  rw [← Array.foldl_toList]
  generalize row.toList = ps
  induction ps generalizing acc with
  | nil => simp [sdotI]
  | cons p ps ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (acc := acc.modify p.1 (· + d * p.2)) (by simpa using h)
    refine ⟨by rw [h1, Array.size_modify], ?_⟩
    rw [h2, rowI_modify h]
    simp only [sdotI, List.map_cons, List.sum_cons]
    push_cast; ring

lemma affineRows_spec (R : Array (Array (ℕ × ℤ))) {x : Array ℝ} : ∀ (As : List ℤ) (i : ℕ)
    (acc : Array ℤ), x.size ≤ acc.size → rowI (affineRows R i As acc) x = rowI acc x +
      ∑ t ∈ range As.length, (As.getD t 0 : ℝ) * sdotI (R.getD (i + t) #[]).toList x
  | [], i, acc, _ => by simp [affineRows]
  | A :: As, i, acc, h => by
    have hs : ∀ t, i + 1 + t = i + (t + 1) := fun t => by ring
    rw [affineRows, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
    split_ifs with hA
    · rw [affineRows_spec R As _ _ h, hA]; simp only [hs]; push_cast; ring
    · obtain ⟨h1, h2⟩ := rowAdd_spec A (R.getD i #[]) h
      rw [affineRows_spec R As _ _ (by rwa [h1]), h2]; simp only [hs]; ring

lemma affineConst_eq (b : Array ℚ) (n : ℕ) : ∀ (As : List ℚ) (i : ℕ), i + As.length ≤ n →
    (affineConst b n i As : ℝ) =
      ∑ t ∈ range As.length, (As.getD t 0 : ℝ) * ((at0 b (i + t) : ℚ) : ℝ)
  | [], _, _ => by simp [affineConst]
  | A :: As, i, h => by
    have hs : ∀ t, i + 1 + t = i + (t + 1) := fun t => by ring
    rw [List.length_cons] at h
    rw [affineConst, List.length_cons, sum_range_succ', ite_eq_left (by omega)]
    push_cast
    rw [affineConst_eq b n As (i + 1) (by omega)]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero, hs]; ring

lemma sdotR_eq (row : Array (ℕ × ℚ)) (x : Array ℝ) :
    sdotR row x = (row.toList.map fun p => (p.2 : ℝ) * at0 x p.1).sum := by
  unfold sdotR
  rw [← Array.foldl_toList]
  have key : ∀ (ps : List (ℕ × ℚ)) (s : ℝ), ps.foldl (fun s p => s + (p.2 : ℝ) * at0 x p.1) s =
      s + (ps.map fun p => (p.2 : ℝ) * at0 x p.1).sum := by
    intro ps
    induction ps with
    | nil => simp
    | cons p ps ih => intro s; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; ring
  rw [key]; ring

lemma lcm_pos_of (l : List ℚ) : ∀ D : ℕ, 0 < D → 0 < l.foldl (fun D w => D.lcm w.den) D := by
  induction l with
  | nil => exact fun D h => h
  | cons a l ih => exact fun D h => ih _ (Nat.lcm_pos h a.den_pos)

/-- The common denominator of sparse rows: above 0, and a multiple of each denominator. -/
lemma rowsDen_spec (rows : Array (Array (ℕ × ℚ))) :
    let D := rows.foldl (fun D row => row.foldl (fun D p => D.lcm p.2.den) D) 1
    0 < D ∧ ∀ row ∈ rows.toList, ∀ p ∈ row.toList, p.2.den ∣ D := by
  have inner : ∀ (ps : List (ℕ × ℚ)) (D : ℕ), (0 < D → 0 < ps.foldl (fun D p => D.lcm p.2.den) D) ∧
      D ∣ ps.foldl (fun D p => D.lcm p.2.den) D ∧
        ∀ p ∈ ps, p.2.den ∣ ps.foldl (fun D p => D.lcm p.2.den) D := by
    intro ps
    induction ps with
    | nil => intro D; simp
    | cons a ps ih =>
      intro D
      obtain ⟨h1, h2, h3⟩ := ih (D.lcm a.2.den)
      refine ⟨fun h => h1 (Nat.lcm_pos h a.2.den_pos), (Nat.dvd_lcm_left _ _).trans h2,
        fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact (Nat.dvd_lcm_right _ _).trans h2
      · exact h3 p hp
  have outer : ∀ (rs : List (Array (ℕ × ℚ))) (D : ℕ),
      (0 < D → 0 < rs.foldl (fun D row => row.foldl (fun D p => D.lcm p.2.den) D) D) ∧
        D ∣ rs.foldl (fun D row => row.foldl (fun D p => D.lcm p.2.den) D) D ∧
          ∀ row ∈ rs, ∀ p ∈ row.toList,
            p.2.den ∣ rs.foldl (fun D row => row.foldl (fun D p => D.lcm p.2.den) D) D := by
    intro rs
    induction rs with
    | nil => intro D; simp
    | cons a rs ih =>
      intro D
      obtain ⟨h1, h2, h3⟩ := ih (a.foldl (fun D p => D.lcm p.2.den) D)
      obtain ⟨g1, g2, g3⟩ := inner a.toList D
      rw [Array.foldl_toList] at g1 g2 g3
      refine ⟨fun h => h1 (g1 h), g2.trans h2, fun row hr p hp => ?_⟩
      rcases List.mem_cons.1 hr with rfl | hr
      · exact (g3 p hp).trans h2
      · exact h3 row hr p hp
  have := outer rows.toList 1
  rw [Array.foldl_toList] at this
  exact ⟨this.1 one_pos, this.2.2⟩

/-- A row of integers over the common denominator. -/
lemma intRows_row (s : ℕ) (rows : Array (Array (ℕ × ℚ))) (b : Array ℚ) (x : Array ℝ) :
    (intRows (.affine s rows b)).rows.size = rows.size ∧ 0 < (intRows (.affine s rows b)).den ∧
      ∀ i (hi : i < rows.size),
        sdotI ((intRows (.affine s rows b)).rows.getD i #[]).toList x =
          (intRows (.affine s rows b)).den * sdotR rows[i] x := by
  obtain ⟨h1, h2⟩ := rowsDen_spec rows
  simp only [intRows]
  set D := rows.foldl (fun D row => row.foldl (fun D p => D.lcm p.2.den) D) 1
  refine ⟨by simp, h1, fun i hi => ?_⟩
  have hrow := h2 rows[i] (by simp)
  rw [sdotR_eq]
  have : (rows.map fun row => row.map fun p => (p.1, Farkas.overDen D p.2)).getD i #[] =
      rows[i].map fun p => (p.1, Farkas.overDen D p.2) := by
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]
  rw [this, Array.toList_map]
  generalize rows[i].toList = ps at hrow
  induction ps with
  | nil => simp [sdotI]
  | cons p ps ih =>
    have e : (Farkas.overDen D p.2 : ℝ) = (p.2 : ℝ) * D := by
      exact_mod_cast Farkas.overDen_eq h1 (hrow p (by simp))
    have := ih fun q hq => hrow q (by simp [hq])
    simp only [sdotI, List.map_cons, List.sum_cons, List.map_map] at this ⊢
    rw [this, e]; ring

lemma affineBack_eq (s : ℕ) (rows : Array (Array (ℕ × ℚ))) (b : Array ℚ) {x : Array ℝ}
    (A : Array ℚ) (c : ℚ) {m : ℕ} (hm : x.size ≤ m) :
    ((affineBack (intRows (.affine s rows b)) b A c m).1 : ℝ) +
        rowV (affineBack (intRows (.affine s rows b)) b A c m).2 x =
      c + rowV A (Array.zipWith (fun row (bi : ℚ) => (bi : ℝ) + sdotR row x) rows b) := by
  obtain ⟨h1, h2, h3⟩ := intRows_row s rows b x
  simp only [affineBack, h1]
  generalize intRows (.affine s rows b) = T at h2 h3 ⊢
  set n := min rows.size b.size with hn
  set As := A.toList.take n with hAs
  set q := As.foldl (fun D w => D.lcm w.den) 1 with hq
  have hq0 : 0 < q := lcm_pos_of As 1 one_pos
  have hdvd : ∀ w ∈ As, w.den ∣ q := (Farkas.dvd_foldl_lcm (fun w => w.den) As 1).2
  have hl : As.length ≤ n := by rw [hAs, List.length_take]; exact min_le_left _ _
  -- the coefficients of the input
  have hmap : ∀ (acc : Array ℤ) (u : ℚ),
      rowV (acc.map fun a : ℤ => if a = 0 then 0 else (a : ℚ) * u) x = u * rowI acc x := by
    intro acc u
    have : (fun a : ℤ => if a = 0 then (0 : ℚ) else (a : ℚ) * u) = fun a : ℤ => (a : ℚ) * u := by
      funext a; split_ifs with ha
      · simp [ha]
      · rfl
    rw [this]
    unfold rowV rowI
    rw [Array.size_map, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [at0_map, ite_eq_left (mem_range.1 hj)]; push_cast; ring
  have hzero : rowI (Array.replicate m 0) x = 0 := by
    refine sum_eq_zero fun j _ => ?_
    rw [at0_eq]; split_ifs <;> simp
  rw [hmap, affineRows_spec T.rows _ 0 _ (by simpa using hm), hzero, zero_add]
  push_cast
  rw [affineConst_eq b n As 0 (by omega)]
  -- the value of the outputs
  have hA : rowV A (Array.zipWith (fun row (bi : ℚ) => (bi : ℝ) + sdotR row x) rows b) =
      ∑ t ∈ range As.length, (As.getD t 0 : ℝ) *
        (((at0 b t : ℚ) : ℝ) + (T.den : ℝ)⁻¹ * sdotI (T.rows.getD t #[]).toList x) := by
    unfold rowV
    have hle : As.length ≤ A.size := by rw [hAs, List.length_take]; simp
    rw [← sum_subset (range_mono hle)]
    · refine sum_congr rfl fun t ht => ?_
      have ht' := mem_range.1 ht
      have htn : t < rows.size ∧ t < b.size := by omega
      rw [at0_zipWith, dite_eq_left_of_eq_true (eq_true htn), h3 t htn.1]
      have e1 : at0 b t = b[t]'htn.2 := by rw [at0_eq, dite_eq_left_of_eq_true (eq_true htn.2)]
      have e2 : As.getD t 0 = at0 A t := by
        rw [hAs, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega)]
        simp [at0, Array.getD_eq_getD_getElem?]
      have hd : (T.den : ℝ) ≠ 0 := by exact_mod_cast h2.ne'
      rw [e1, e2]; field_simp
    · intro t ht ht'
      have ht1 := mem_range.1 ht
      have ht2 : ¬ t < As.length := fun h => ht' (mem_range.2 h)
      rw [hAs, List.length_take, Array.length_toList] at ht2
      rw [at0_zipWith, dite_eq_right_of_eq_false (eq_false (by omega))]; simp
  rw [hA]
  simp only [List.length_map, Nat.zero_add, mul_add, sum_add_distrib]
  rw [mul_sum, add_assoc]
  congr 2
  refine sum_congr rfl fun t ht => ?_
  have ht' := mem_range.1 ht
  have e : ((As.map (Farkas.overDen q)).getD t 0 : ℝ) = (As.getD t 0 : ℝ) * q := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem ht']
    simp only [Option.map_some, Option.getD_some]
    exact_mod_cast Farkas.overDen_eq hq0 (hdvd _ (List.getElem_mem ht'))
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hd : (T.den : ℝ) ≠ 0 := by exact_mod_cast h2.ne'
  rw [e]; field_simp

/-- **A leaky ReLU over an interval, with any slope**: `d z + leakyConst a A d l u ≤ A f(z)` for
`z` in `[l, u]`. -/
theorem leakyConst_le {a A d l u : ℚ} {z : ℝ} (h1 : (l : ℝ) ≤ z) (h2 : z ≤ u) :
    d * z + leakyConst a A d l u ≤ A * leakyRR a z := by
  have hl : (leakyConst a A d l u : ℝ) ≤ A * leakyRR a l - d * l := by
    rw [← leakyR_cast]; unfold leakyConst; split_ifs
    · exact_mod_cast (min_le_right _ _).trans (min_le_left _ _)
    · exact_mod_cast min_le_left _ _
  have hu : (leakyConst a A d l u : ℝ) ≤ A * leakyRR a u - d * u := by
    rw [← leakyR_cast]; unfold leakyConst; split_ifs
    · exact_mod_cast (min_le_right _ _).trans (min_le_right _ _)
    · exact_mod_cast min_le_right _ _
  have h0 : l < 0 → 0 < u → (leakyConst a A d l u : ℝ) ≤ 0 := by
    intro h3 h4
    unfold leakyConst
    rw [ite_eq_left ⟨h3, h4⟩]
    exact_mod_cast min_le_left _ _
  generalize (leakyConst a A d l u : ℝ) = k at hl hu h0 ⊢
  -- a function linear on `[p, q]` is at least `k` if it is at both ends
  have lin : ∀ {m p q : ℝ}, k ≤ m * p → k ≤ m * q → p ≤ z → z ≤ q → k ≤ m * z := by
    intro m p q hp hq h3 h4
    rcases le_total 0 m with hm | hm
    · exact hp.trans (mul_le_mul_of_nonneg_left h3 hm)
    · exact hq.trans (mul_le_mul_of_nonpos_left h4 hm)
  have pos : ∀ {t : ℝ}, 0 ≤ t → leakyRR a t = t := fun h => by simp [leakyRR, h]
  have neg : ∀ {t : ℝ}, t ≤ 0 → leakyRR a t = a * t := fun {t} h => by
    unfold leakyRR; split_ifs with h'
    · rw [le_antisymm h h']; ring
    · rfl
  rcases le_total 0 z with hz | hz
  · rw [pos hz]
    rw [pos (hz.trans h2)] at hu
    rcases le_or_gt 0 (l : ℝ) with h3 | h3
    · rw [pos h3] at hl
      have := lin (m := A - d) (by linarith) (by linarith) h1 h2
      linarith
    · rcases (hz.trans h2).eq_or_lt with h4 | h4
      · have : z = 0 := le_antisymm (by linarith) hz
        subst this; rw [← h4] at hu; linarith
      · have := h0 (by exact_mod_cast h3) (by exact_mod_cast h4)
        have := lin (m := A - d) (p := 0) (by linarith) (by linarith) hz h2
        linarith
  · rw [neg hz]
    rw [neg (h1.trans hz)] at hl
    rcases le_or_gt (u : ℝ) 0 with h3 | h3
    · rw [neg h3] at hu
      have := lin (m := A * a - d) (by linarith) (by linarith) h1 h2
      linarith
    · rcases (h1.trans hz).eq_or_lt with h4 | h4
      · have : z = 0 := le_antisymm hz (by linarith)
        subst this; rw [h4] at hl; linarith
      · have := h0 (by exact_mod_cast h4) (by exact_mod_cast h3)
        have := lin (m := A * a - d) (q := 0) (by linarith) (by linarith) h1 hz
        linarith

lemma roundSlope_le (q : ℚ) : roundSlope q ≤ q := by
  unfold roundSlope
  rw [div_le_iff₀ (by positivity)]
  exact Rat.floor_le _

/-- **A quick slope needs no constant.** -/
lemma quickSlope_le {a A l u d : ℚ} (h : quickSlope a A l u = some d) {z : ℝ} (h1 : (l : ℝ) ≤ z)
    (h2 : z ≤ u) : (d : ℝ) * z ≤ A * leakyRR a z := by
  unfold quickSlope at h
  split_ifs at h with hl hu
  · obtain rfl := Option.some.inj h
    have hz : (0 : ℝ) ≤ z := le_trans (by exact_mod_cast hl) h1
    rw [leakyRR, ite_eq_left hz]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast roundSlope_le A) hz
  · obtain rfl := Option.some.inj h
    have hz : z ≤ 0 := h2.trans (by exact_mod_cast hu.1)
    have : leakyRR a z = 0 := by
      unfold leakyRR; split_ifs with h0
      · exact le_antisymm hz h0
      · rw [hu.2]; simp
    rw [this]; simp

lemma leakyBack_le (a : ℚ) {l u : Array ℚ} {x : Array ℝ} (hx : BoxA l u x) :
    ∀ (As : List ℚ) (j : ℕ) (ps : List (ℕ × ℚ)) (c : ℚ) (acc : Array ℚ), x.size ≤ acc.size →
      ((leakyBack a l u j As ps c acc).1 : ℝ) + rowV (leakyBack a l u j As ps c acc).2 x ≤
        c + rowV acc x + rowL j As (x.map (leakyRR a))
  | [], j, ps, c, acc, _ => by simp [leakyBack, rowL]
  | A :: As, j, ps, c, acc, h => by
    simp only [leakyBack, rowL]
    by_cases h0 : A = 0 ∧ ps = []
    · rw [ite_eq_left h0]
      refine (leakyBack_le a hx As _ _ _ _ h).trans ?_
      rw [h0.1]; simp
    rw [ite_eq_right h0, at0_map]
    by_cases hj : j < l.size
    · have hjx : j < x.size := hx.1 ▸ hj
      rw [show (if j < x.size then leakyRR a (at0 x j) else 0) = leakyRR a (at0 x j) from
        ite_eq_left hjx, ite_eq_left hj]
      cases hq : (if isGiven j ps = true then none
          else quickSlope a A (at0 l j) (at0 u j)) with
      | some d =>
        have hq' : quickSlope a A (at0 l j) (at0 u j) = some d := by
          split_ifs at hq
          exact hq
        have hle := quickSlope_le hq' (hx.2.2 j).1 (hx.2.2 j).2
        dsimp only
        split_ifs with h1
        · refine (leakyBack_le a hx As _ _ _ _ h).trans ?_
          rw [h1] at hle; push_cast at hle; linarith
        · refine (leakyBack_le a hx As _ _ _ _ (by rwa [bump_size])).trans ?_
          rw [rowV_bump h]; linarith
      | none =>
        refine (leakyBack_le a hx As _ _ _ _ (by rwa [bump_size])).trans ?_
        rw [rowV_bump h]
        have := leakyConst_le (a := a) (A := A)
          (d := roundSlope (pick a A (at0 l j) (at0 u j) j ps).1) (hx.2.2 j).1 (hx.2.2 j).2
        push_cast
        linarith
    · have hjx : ¬ j < x.size := hx.1 ▸ hj
      rw [show (if j < x.size then leakyRR a (at0 x j) else 0) = 0 from ite_eq_right hjx,
        ite_eq_right hj]
      refine (leakyBack_le a hx As _ _ _ _ h).trans ?_
      simp

lemma le_gmaxR (x : Array ℝ) {g : Array ℕ} {j : ℕ} (hj : j ∈ g) : at0 x j ≤ gmaxR x g := by
  unfold gmaxR
  have hj' : j ∈ g.toList := by simpa using hj
  rcases hg : g.toList with _ | ⟨i, is⟩
  · rw [hg] at hj'; simp at hj'
  · rw [hg] at hj'
    have key : ∀ (ks : List ℕ) (m : ℝ), m ≤ ks.foldl (fun m k => max m (at0 x k)) m ∧
        ∀ k ∈ ks, at0 x k ≤ ks.foldl (fun m k => max m (at0 x k)) m := by
      intro ks
      induction ks with
      | nil => intro m; simp
      | cons k ks ih =>
        intro m
        obtain ⟨h1, h2⟩ := ih (max m (at0 x k))
        refine ⟨(le_max_left _ _).trans h1, fun k' hk' => ?_⟩
        rcases List.mem_cons.1 hk' with rfl | hk'
        · exact (le_max_right _ _).trans h1
        · exact h2 k' hk'
    rcases List.mem_cons.1 hj' with rfl | hj'
    · exact (key is _).1
    · exact (key is _).2 j hj'

lemma gmaxR_le {x : Array ℝ} {g : Array ℕ} {j : ℕ} {t : ℝ} (hj : j ∈ g)
    (h : ∀ i ∈ g, at0 x i ≤ t) : gmaxR x g ≤ t := by
  unfold gmaxR
  have hj' : j ∈ g.toList := by simpa using hj
  have h' : ∀ i ∈ g.toList, at0 x i ≤ t := fun i hi => h i (by simpa using hi)
  rcases hg : g.toList with _ | ⟨i, is⟩
  · rw [hg] at hj'; simp at hj'
  · rw [hg] at h'
    have key : ∀ (ks : List ℕ) (m : ℝ), m ≤ t → (∀ k ∈ ks, at0 x k ≤ t) →
        ks.foldl (fun m k => max m (at0 x k)) m ≤ t := by
      intro ks
      induction ks with
      | nil => intro m hm _; exact hm
      | cons k ks ih =>
        intro m hm hk
        exact ih _ (max_le hm (hk k (by simp))) fun k' hk' => hk k' (by simp [hk'])
    exact key is _ (h' i (by simp)) fun k hk => h' k (by simp [hk])

lemma lowAt_le {l u : Array ℚ} {x : Array ℝ} (hx : BoxA l u x) (j : ℕ) (w : ℚ) :
    (lowAt l u j w : ℝ) ≤ w * at0 x j := by
  obtain ⟨h1, h2⟩ := hx.2.2 j
  unfold lowAt
  split_ifs with hw
  · push_cast; exact mul_le_mul_of_nonneg_left h1 (by exact_mod_cast hw)
  · push_cast; exact mul_le_mul_of_nonpos_left h2 (by exact_mod_cast (not_le.1 hw).le)

/-- The maximum over a group is one of its entries. -/
lemma gmaxR_mem (x : Array ℝ) {g : Array ℕ} (hg : g.toList ≠ []) :
    ∃ j ∈ g.toList, gmaxR x g = at0 x j := by
  unfold gmaxR
  rcases h : g.toList with _ | ⟨i, is⟩
  · exact absurd h hg
  · have key : ∀ (ks : List ℕ) (m : ℝ), ks.foldl (fun m k => max m (at0 x k)) m = m ∨
        ∃ k ∈ ks, ks.foldl (fun m k => max m (at0 x k)) m = at0 x k := by
      intro ks
      induction ks with
      | nil => intro m; exact Or.inl rfl
      | cons k ks ih =>
        intro m
        rw [List.foldl_cons]
        rcases ih (max m (at0 x k)) with h1 | ⟨k', hk', h1⟩
        · rcases max_choice m (at0 x k) with h2 | h2
          · exact Or.inl (by rw [h1, h2])
          · exact Or.inr ⟨k, by simp, by rw [h1, h2]⟩
        · exact Or.inr ⟨k', by simp [hk'], h1⟩
    rcases key is (at0 x i) with h1 | ⟨k, hk, h1⟩
    · exact ⟨i, by simp, h1⟩
    · exact ⟨k, by simp [hk], h1⟩

/-- **A maximum, with any slopes**: `Σ d_j x_j + maxConst ≤ A x_q` for every entry `q` of the list.
-/
lemma maxConst_le {l u : Array ℚ} {x : Array ℝ} (hx : BoxA l u x) (A : ℚ) {ds : List (ℕ × ℚ)}
    {q : ℕ × ℚ} (hq : q ∈ ds) :
    (ds.map fun p => (p.2 : ℝ) * at0 x p.1).sum + maxConst l u A ds ≤ A * at0 x q.1 := by
  set T := (ds.map fun p => lowAt l u p.1 (-p.2)).sum with hT
  -- the constant is at most the value for `q`
  have h1 : maxConst l u A ds ≤ T - lowAt l u q.1 (-q.2) + lowAt l u q.1 (A - q.2) := by
    unfold maxConst
    rcases ds with _ | ⟨p, ps⟩
    · simp at hq
    · dsimp only
      rw [← hT]
      have key : ∀ (v : ℕ × ℚ → ℚ) (qs : List (ℕ × ℚ)) (m : ℚ),
          qs.foldl (fun m q => min m (v q)) m ≤ m ∧
            ∀ q ∈ qs, qs.foldl (fun m q => min m (v q)) m ≤ v q := by
        intro v qs
        induction qs with
        | nil => intro m; simp
        | cons a qs ih =>
          intro m
          obtain ⟨g1, g2⟩ := ih (min m (v a))
          refine ⟨g1.trans (min_le_left _ _), fun q hq => ?_⟩
          rcases List.mem_cons.1 hq with rfl | hq
          · exact g1.trans (min_le_right _ _)
          · exact g2 q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact (key _ ps _).1
      · exact (key _ ps _).2 q hq
  -- the terms `lowAt (−d) + d x` are at most 0, so their sum is at most any one of them
  have h2 : (T : ℝ) + (ds.map fun p => (p.2 : ℝ) * at0 x p.1).sum ≤
      lowAt l u q.1 (-q.2) + q.2 * at0 x q.1 := by
    have hneg : ∀ p : ℕ × ℚ, (lowAt l u p.1 (-p.2) : ℝ) + p.2 * at0 x p.1 ≤ 0 := fun p => by
      have := lowAt_le hx p.1 (-p.2)
      push_cast at this; linarith
    rw [hT]
    clear h1 hT T
    induction ds with
    | nil => simp at hq
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, Rat.cast_add]
      have hall : (((ps.map fun p => lowAt l u p.1 (-p.2)).sum : ℚ) : ℝ) +
          (ps.map fun p => (p.2 : ℝ) * at0 x p.1).sum ≤ 0 := by
        clear ih hq
        induction ps with
        | nil => simp
        | cons a ps ih2 =>
          simp only [List.map_cons, List.sum_cons, Rat.cast_add]
          linarith [hneg a]
      rcases List.mem_cons.1 hq with rfl | hq
      · linarith
      · linarith [ih hq, hneg p]
  have h3 := lowAt_le hx q.1 (A - q.2)
  have h1' : (maxConst l u A ds : ℝ) ≤
      T - lowAt l u q.1 (-q.2) + lowAt l u q.1 (A - q.2) := by exact_mod_cast h1
  push_cast at h3
  linarith

lemma foldl_bump {x : Array ℝ} : ∀ (ds : List (ℕ × ℚ)) (acc : Array ℚ), x.size ≤ acc.size →
    (ds.foldl (fun acc p => bump acc p.1 p.2) acc).size = acc.size ∧
      rowV (ds.foldl (fun acc p => bump acc p.1 p.2) acc) x =
        rowV acc x + (ds.map fun p => (p.2 : ℝ) * at0 x p.1).sum
  | [], acc, _ => by simp
  | p :: ds, acc, h => by
    obtain ⟨h1, h2⟩ := foldl_bump ds (bump acc p.1 p.2) (by rwa [bump_size])
    rw [List.foldl_cons]
    refine ⟨by rw [h1, bump_size], ?_⟩
    rw [h2, rowV_bump h, List.map_cons, List.sum_cons]; ring

lemma maxBack_le {l u : Array ℚ} {x : Array ℝ} (hx : BoxA l u x) (groups : Array (Array ℕ)) :
    ∀ (As : List ℚ) (k : ℕ) (ps : List (ℕ × ℚ)) (c : ℚ) (acc : Array ℚ), x.size ≤ acc.size →
      ((maxBack l u groups k As ps c acc).1 : ℝ) + rowV (maxBack l u groups k As ps c acc).2 x ≤
        c + rowV acc x + rowL k As (groups.map (gmaxR x))
  | [], k, ps, c, acc, _ => by simp [maxBack, rowL]
  | A :: As, k, ps, c, acc, h => by
    by_cases h1 : A = 0 ∨ ¬ k < groups.size
    · simp only [maxBack, rowL, ite_eq_left h1]
      refine (maxBack_le hx groups As _ _ _ _ h).trans ?_
      rw [at0_map']
      rcases h1 with rfl | h1
      · simp
      · simp [h1]
    have hk : k < groups.size := by
      by_contra h2; exact h1 (Or.inr h2)
    have hg : groups.getD k #[] = groups[k] := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk]
    simp only [maxBack, rowL, ite_eq_right h1]
    rw [at0_map', dite_eq_left_of_eq_true (eq_true hk), hg]
    split_ifs with h3 h4
    · -- an entry of the group
      refine (maxBack_le hx groups As _ _ _ _ (by rwa [bump_size])).trans ?_
      rw [rowV_bump h]
      set j := argLow l groups[k]
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Array.all_eq_true',
        beq_iff_eq, Array.contains_iff_mem] at h3
      obtain ⟨hj, hA⟩ := h3
      have hle := le_gmaxR x hj
      have : (A : ℝ) * at0 x j ≤ A * gmaxR x groups[k] := by
        rcases hA with hA | hA
        · exact mul_le_mul_of_nonneg_left hle (by exact_mod_cast hA)
        · have : gmaxR x groups[k] ≤ at0 x j := gmaxR_le hj fun i hi => by
            rcases hA i hi with rfl | h5
            · exact le_rfl
            · exact ((hx.2.2 i).2.trans (by exact_mod_cast h5)).trans (hx.2.2 j).1
          rw [le_antisymm this hle]
      linarith
    · -- a line above the maximum
      obtain ⟨h5, h6⟩ := h4
      revert h5 h6
      generalize maxLine l u (A * (pickFactor k ps).1) groups[k].toList = ds
      intro h5 h6
      have hne : groups[k].toList ≠ [] := fun h7 => by
        rw [h7, List.reverse_nil, List.map_eq_nil_iff] at h5; exact h6 h5
      obtain ⟨j, hj, hmax⟩ := gmaxR_mem x hne
      have hj' : j ∈ ds.map (·.1) := by rw [h5]; simpa using hj
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj'
      obtain ⟨b1, b2⟩ := foldl_bump (x := x) ds acc h
      refine (maxBack_le hx groups As _ _ _ _ (by rwa [b1])).trans ?_
      rw [b2, hmax]
      have := maxConst_le hx A hq
      push_cast
      linarith
    · -- the box of the maximum
      refine (maxBack_le hx groups As _ _ _ _ h).trans ?_
      have b1 := gmax_le_gmaxR (fun j => (hx.2.2 j).1) groups[k]
      have b2 := gmaxR_le_gmax (fun j => (hx.2.2 j).2) groups[k]
      have : ((min (A * gmax l groups[k]) (A * gmax u groups[k]) : ℚ) : ℝ) ≤
          A * gmaxR x groups[k] := by
        push_cast
        rcases le_total 0 (A : ℝ) with hA | hA
        · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left b1 hA)
        · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left b2 hA)
      push_cast at this ⊢
      linarith

lemma boxLow_le {l u : Array ℚ} {x : Array ℝ} (hx : BoxA l u x) : ∀ (As : List ℚ) (j : ℕ),
    (boxLow l u j As : ℝ) ≤ rowL j As x
  | [], _ => by simp [boxLow, rowL]
  | A :: As, j => by
    have ih := boxLow_le hx As (j + 1)
    obtain ⟨h1, h2⟩ := hx.2.2 j
    simp only [boxLow, rowL]
    split_ifs with hA
    · have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ A by exact_mod_cast hA)
      push_cast; linarith
    · have := mul_le_mul_of_nonpos_left h2
        (show (A : ℝ) ≤ 0 by exact_mod_cast (not_le.1 hA).le)
      push_cast; linarith

/-- **One operation back gives a lower bound.** -/
theorem opBack_le {bs : Boxes} {vals : Array (Array ℝ)} (hB : Inv bs vals)
    (sl : Array (List (ℕ × ℚ))) (i : ℕ) (op : GOp) (hv : node vals (i + 1) = op.evalR vals)
    (hok : op.ok bs = true) (A : Array ℚ) (c : ℚ) {T : Table}
    {tab : Array IRows} (ht : tab.getD i default = intRows op)
    (hr : ∀ s ∈ reads op, s < T.size) :
    ((opBack tab bs sl i op A c T).1 : ℝ) + tabV (opBack tab bs sl i op A c T).2 vals ≤
      c + tabV T vals + rowV A (node vals (i + 1)) := by
  have hz : ∀ s, (node vals s).size ≤ (zerosOf bs s).size := fun s => by
    simp [zerosOf, (hB s).1]
  have hz0 : ∀ s, rowV (zerosOf bs s) (node vals s) = 0 := fun s => rowV_zeros _ _
  have smooth : ((c + boxLow (nodeB bs (i + 1)).1 (nodeB bs (i + 1)).2 0 A.toList : ℚ) : ℝ) +
      tabV T vals ≤ c + tabV T vals + rowV A (node vals (i + 1)) := by
    have := boxLow_le (hB (i + 1)) A.toList 0
    rw [rowL_toList] at this
    push_cast; linarith
  cases op with
  | affine s rows b =>
    have h := affineBack_eq s rows b A c (x := node vals s) (m := (nodeB bs s).1.size)
      (hB s).1.ge
    simp only [opBack]
    rw [ht]
    rw [tabV_addTo (hr s (by simp [reads])), hv, GOp.evalR]
    linarith
  | relu s =>
    have h := leakyBack_le 0 (hB s) A.toList 0 (sl.getD i []) c (zerosOf bs s) (hz s)
    rw [rowL_toList, hz0] at h
    have e : (node vals s).map (max 0) = (node vals s).map (leakyRR 0) := by
      congr 1; funext t; unfold leakyRR
      split_ifs with ht
      · exact max_eq_right ht
      · simp [max_eq_left (not_le.1 ht).le]
    simp only [opBack]
    rw [tabV_addTo (hr s (by simp [reads])), hv, GOp.evalR, e]
    linarith
  | leaky s a =>
    have h := leakyBack_le a (hB s) A.toList 0 (sl.getD i []) c (zerosOf bs s) (hz s)
    rw [rowL_toList, hz0] at h
    simp only [opBack]
    rw [tabV_addTo (hr s (by simp [reads])), hv, GOp.evalR]
    linarith
  | add p q =>
    simp only [opBack]
    rw [tabV_addTo (by rw [addTo_size]; exact hr q (by simp [reads])),
      tabV_addTo (hr p (by simp [reads])), hv, GOp.evalR]
    have hs : (node vals p).size = (node vals q).size := by
      rw [← (hB p).1, ← (hB q).1]; simpa [GOp.ok] using hok
    refine le_of_eq ?_
    have : rowV A (Array.zipWith (· + ·) (node vals p) (node vals q)) =
        rowV A (node vals p) + rowV A (node vals q) := by
      unfold rowV
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [at0_zipWith']
      split_ifs with hj
      · ring
      · rw [at0_out (x := node vals p) (by omega), at0_out (x := node vals q) (by omega)]; ring
    rw [this]; ring
  | maxpool s groups =>
    have h := maxBack_le (hB s) groups A.toList 0 (sl.getD i []) c (zerosOf bs s) (hz s)
    rw [rowL_toList, hz0] at h
    simp only [opBack]
    rw [tabV_addTo (hr s (by simp [reads])), hv, GOp.evalR]
    linarith
  | sigmoid s => exact smooth
  | tanh s => exact smooth
  | softmax s => exact smooth

/-- Going back one operation keeps the size of the table, and touches only the nodes it reads. -/
lemma opBack_table (tab : Array IRows) (bs : Boxes) (sl : Array (List (ℕ × ℚ))) (i : ℕ)
    (op : GOp) (A : Array ℚ)
    (c : ℚ) (T : Table) : (opBack tab bs sl i op A c T).2.size = T.size ∧
      ∀ k, (∀ s ∈ reads op, k ≠ s) → (opBack tab bs sl i op A c T).2.getD k #[] = T.getD k #[] := by
  have one : ∀ (T : Table) (s k : ℕ) (v : Array ℚ), k ≠ s →
      (addTo T s v).getD k #[] = T.getD k #[] := fun T s k v h => by
    rw [getD_addTo, ite_eq_right (fun h' => h h'.1)]
  cases op with
  | add a b =>
    refine ⟨by simp only [opBack, addTo_size], fun k hk => ?_⟩
    simp only [opBack]
    rw [one _ _ _ _ (hk b (by simp [reads])), one _ _ _ _ (hk a (by simp [reads]))]
  | affine s _ _ => exact ⟨addTo_size _ _ _, fun k hk => one _ _ _ _ (hk s (by simp [reads]))⟩
  | relu s => exact ⟨addTo_size _ _ _, fun k hk => one _ _ _ _ (hk s (by simp [reads]))⟩
  | leaky s _ => exact ⟨addTo_size _ _ _, fun k hk => one _ _ _ _ (hk s (by simp [reads]))⟩
  | maxpool s _ => exact ⟨addTo_size _ _ _, fun k hk => one _ _ _ _ (hk s (by simp [reads]))⟩
  | sigmoid _ => exact ⟨rfl, fun _ _ => rfl⟩
  | tanh _ => exact ⟨rfl, fun _ _ => rfl⟩
  | softmax _ => exact ⟨rfl, fun _ _ => rfl⟩

/-! ### A run of the network -/

/-- What the values of the nodes must be: the output of each operation, which reads nodes before. -/
structure Run (ops : Array GOp) (vals : Array (Array ℝ)) : Prop where
  /-- Each operation gives the next node. -/
  step : ∀ i < ops.size, node vals (i + 1) = (ops.getD i default).evalR vals
  /-- Each operation reads nodes before its own. -/
  before : ∀ i < ops.size, ∀ s ∈ reads (ops.getD i default), s ≤ i

/-- The conditions of the operations on the boxes. -/
def OkAll (ops : Array GOp) (bs : Boxes) : Prop :=
  ∀ i < ops.size, (ops.getD i default).ok bs = true

/-- **Going back through the operations gives a lower bound**, whatever the slopes. -/
theorem goBack_le {ops : Array GOp} {vals : Array (Array ℝ)} (hR : Run ops vals) {bs : Boxes}
    (hB : Inv bs vals) (hO : OkAll ops bs) (sl : Array (List (ℕ × ℚ))) :
    ∀ (n : ℕ), n ≤ ops.size → ∀ (c : ℚ) (T : Table), n < T.size →
      (∀ k, n < k → T.getD k #[] = #[]) →
        (goBack ops (tabOf ops) bs sl n c T : ℝ) ≤ c + tabV T vals
  | 0, _, c, T, hT, hk => by
    have h := boxLow_le (hB 0) (T.getD 0 #[]).toList 0
    rw [rowL_toList] at h
    have : tabV T vals = rowV (T.getD 0 #[]) (node vals 0) := by
      unfold tabV
      rw [sum_eq_single 0]
      · intro k _ hk0
        rw [hk k (by omega), rowV_empty]
      · intro h0; exact absurd (mem_range.2 hT) h0
    simp only [goBack]
    rw [this]; push_cast; linarith
  | n + 1, hn, c, T, hT, hk => by
    have hc := tabV_clear T (n + 1) vals
    rw [goBack]
    dsimp only
    generalize hA : T.getD (n + 1) #[] = A at hc ⊢
    split_ifs with hE
    · refine goBack_le hR hB hO sl n (by omega) c T (by omega) fun k hk' => ?_
      rcases Nat.lt_or_ge (n + 1) k with h | h
      · exact hk k h
      · obtain rfl : k = n + 1 := by omega
        rw [hA]; exact Array.isEmpty_iff.1 hE
    · have hs : (T.setIfInBounds (n + 1) #[]).size = T.size := by simp
      have hclear := getD_clear T (n + 1)
      generalize T.setIfInBounds (n + 1) #[] = T' at hc hs hclear ⊢
      have hb := hR.before n (by omega)
      have hstep := hR.step n (by omega)
      have hok := hO n (by omega)
      have htab : (tabOf ops).getD n default = intRows (ops.getD n default) := by
        simp [tabOf, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem
          (show n < ops.size by omega)]
      generalize ops.getD n default = op at hb hstep hok htab ⊢
      obtain ⟨t1, t2⟩ := opBack_table (tabOf ops) bs sl n op A c T'
      refine (goBack_le hR hB hO sl n (by omega) _ _ (by rw [t1, hs]; omega)
        fun k hk' => ?_).trans ?_
      · rw [t2 k fun s hs' => by have := hb s hs'; omega, hclear]
        split_ifs with h
        · rfl
        · exact hk k (by omega)
      · have h := opBack_le hB sl n op hstep hok A c (T := T') htab
          fun s hs' => by have := hb s hs'; omega
        linarith

lemma getD_replicate (n k : ℕ) : (Array.replicate n (#[] : Array ℚ)).getD k #[] = #[] := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split_ifs <;> rfl

/-- **A lower bound of a form in one node and the input.** -/
theorem nodeLow_le {ops : Array GOp} {vals : Array (Array ℝ)} (hR : Run ops vals) {bs : Boxes}
    (hB : Inv bs vals) (hO : OkAll ops bs) (sl : Array (List (ℕ × ℚ))) {i : ℕ}
    (hi : i ≤ ops.size) (c : ℚ) (C e : Array ℚ) :
    (nodeLow ops (tabOf ops) bs sl i c C e : ℝ) ≤
      c + rowV C (node vals i) + rowV e (node vals 0) := by
  unfold nodeLow
  refine (goBack_le hR hB hO sl i hi c _ (by simp [addTo_size]) fun k hk => ?_).trans ?_
  · rw [getD_addTo, ite_eq_right (fun h => by have := h.1; omega), getD_addTo,
      ite_eq_right (fun h => by have := h.1; omega), getD_replicate]
  · rw [tabV_addTo (by simp [addTo_size]), tabV_addTo (by simp)]
    have : tabV (Array.replicate (i + 1) #[]) vals = 0 :=
      sum_eq_zero fun k _ => by rw [getD_replicate, rowV_empty]
    rw [this]; linarith

/-! ### Narrower boxes -/

lemma nodeB_modify (bs : Boxes) (i k : ℕ) (f : Array ℚ × Array ℚ → Array ℚ × Array ℚ)
    (hf : f (#[], #[]) = (#[], #[])) :
    nodeB (bs.modify i f) k = if k = i then f (nodeB bs i) else nodeB bs k := by
  simp only [nodeB, Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases h : i = k
  · subst h
    simp only [ite_true]
    cases bs[i]? <;> simp [hf]
  · have : ¬ k = i := fun h' => h h'.symm
    simp [h, this]

lemma at0_modify (x : Array ℚ) (j k : ℕ) (f : ℚ → ℚ) :
    at0 (x.modify j f) k = if k = j ∧ j < x.size then f (at0 x j) else at0 x k := by
  simp only [at0, Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases h : j = k
  · subst h
    by_cases hj : j < x.size <;> simp [hj]
  · have : ¬ k = j := fun h' => h h'.symm
    simp [h, this]

/-- **Cutting the interval of an entry by a true fact** keeps the values in their boxes. -/
lemma narrow_inv {bs : Boxes} {vals : Array (Array ℝ)} (hB : Inv bs vals) {i j : ℕ} {p : ℚ × ℚ}
    (hp : (p.1 : ℝ) ≤ at0 (node vals i) j ∧ at0 (node vals i) j ≤ p.2) :
    Inv (narrow bs i j p) vals := by
  intro k
  unfold narrow
  rw [nodeB_modify _ _ _ _ (by simp)]
  split_ifs with hk
  · subst hk
    obtain ⟨h1, h2, h3⟩ := hB k
    refine ⟨by simpa using h1, by simpa using h2, fun t => ?_⟩
    simp only [at0_modify]
    constructor
    · split_ifs with h
      · obtain ⟨rfl, _⟩ := h
        push_cast; exact max_le hp.1 (h3 t).1
      · exact (h3 t).1
    · split_ifs with h
      · obtain ⟨rfl, _⟩ := h
        push_cast; exact le_min hp.2 (h3 t).2
      · exact (h3 t).2
  · exact hB k

lemma narrow_size (bs : Boxes) (i j : ℕ) (p : ℚ × ℚ) (k : ℕ) :
    (nodeB (narrow bs i j p) k).1.size = (nodeB bs k).1.size := by
  unfold narrow
  rw [nodeB_modify _ _ _ _ (by simp)]
  split_ifs with h
  · subst h; simp
  · rfl

lemma rowV_unit (j : ℕ) (s : ℚ) (x : Array ℝ) : rowV (unitArr j s) x = s * at0 x j := by
  have hs : (unitArr j s).size = j + 1 := by simp [unitArr]
  unfold rowV
  rw [hs, sum_eq_single j]
  · congr 2
    simp [unitArr, at0, Array.getD_eq_getD_getElem?]
  · intro k hk hkj
    have hk' := mem_range.1 hk
    have : at0 (unitArr j s) k = 0 := by
      simp only [unitArr, at0, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
      rw [ite_eq_right (fun h => hkj h.symm)]
      simp [hk']
    rw [this]; simp
  · intro h; exact absurd (mem_range.2 (Nat.lt_succ_self j)) h

/-- **The range found by going back holds the entry.** -/
lemma entryRange_mem {ops : Array GOp} {vals : Array (Array ℝ)} (hR : Run ops vals) {bs : Boxes}
    (hB : Inv bs vals) (hO : OkAll ops bs) {i : ℕ} (hi : i ≤ ops.size) (j : ℕ) :
    ((entryRange ops (tabOf ops) bs i j).1 : ℝ) ≤ at0 (node vals i) j ∧
      at0 (node vals i) j ≤ (entryRange ops (tabOf ops) bs i j).2 := by
  have h1 := nodeLow_le hR hB hO #[] hi 0 (unitArr j 1) #[]
  have h2 := nodeLow_le hR hB hO #[] hi 0 (unitArr j (-1)) #[]
  rw [rowV_unit, rowV_empty] at h1 h2
  push_cast at h1 h2
  constructor
  · refine le_trans ?_
      (show ((nodeLow ops (tabOf ops) bs #[] i 0 (unitArr j 1) #[] : ℚ) : ℝ) ≤ _ by linarith)
    exact_mod_cast _root_.Englib.Float.downQ_le _
  · refine le_trans
      (show _ ≤ ((-nodeLow ops (tabOf ops) bs #[] i 0 (unitArr j (-1)) #[] : ℚ) : ℝ) by
      push_cast; linarith) ?_
    exact_mod_cast _root_.Englib.Float.le_upQ _

/-- The conditions of the operations depend on the sizes of the boxes only. -/
lemma okAll_of_size {ops : Array GOp} {bs bs' : Boxes} (h : OkAll ops bs)
    (hs : ∀ k, (nodeB bs' k).1.size = (nodeB bs k).1.size) : OkAll ops bs' := by
  intro i hi
  have := h i hi
  revert this
  cases ops.getD i default <;> simp only [GOp.ok, hs] <;> exact id

lemma narrowNode_inv {ops : Array GOp} {vals : Array (Array ℝ)} (hR : Run ops vals) {bs : Boxes}
    (hB : Inv bs vals) (hO : OkAll ops bs) {i : ℕ} (hi : i ≤ ops.size) (js : List ℕ) :
    Inv (narrowNode ops (tabOf ops) bs i js) vals ∧
      ∀ k, (nodeB (narrowNode ops (tabOf ops) bs i js) k).1.size = (nodeB bs k).1.size := by
  unfold narrowNode
  rw [Par.map_eq]
  have hq : ∀ q ∈ js.map fun j => (j, entryRange ops (tabOf ops) bs i j),
      (q.2.1 : ℝ) ≤ at0 (node vals i) q.1 ∧ at0 (node vals i) q.1 ≤ q.2.2 := by
    intro q hq
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hq
    exact entryRange_mem hR hB hO hi j
  generalize (js.map fun j => (j, entryRange ops (tabOf ops) bs i j)) = qs at hq
  clear hO
  induction qs generalizing bs with
  | nil => exact ⟨hB, fun _ => rfl⟩
  | cons q qs ih =>
    obtain ⟨h1, h2⟩ := ih (bs := narrow bs i q.1 q.2) (narrow_inv hB (hq q (by simp)))
      fun q' h => hq q' (by simp [h])
    exact ⟨h1, fun k => (h2 k).trans (narrow_size _ _ _ _ _)⟩

lemma again_inv {ops : Array GOp} {vals : Array (Array ℝ)} (hR : Run ops vals) {bs : Boxes}
    (hB : Inv bs vals) (hO : OkAll ops bs) {i : ℕ} (hi : i < ops.size) :
    Inv (again ops bs i) vals ∧
      ∀ k, (nodeB (again ops bs i) k).1.size = (nodeB bs k).1.size := by
  have hm := GOp.box_mem (ops.getD i default) hB (hO i hi)
  rw [← hR.step i hi] at hm
  have h0 := hB (i + 1)
  unfold again
  generalize GOp.box bs (ops.getD i default) = b at hm ⊢
  dsimp only
  refine ⟨fun k => ?_, fun k => ?_⟩
  · rw [nodeB_modify _ _ _ _ (by simp)]
    split_ifs with hk
    · subst hk
      refine ⟨by simp [h0.1, hm.1], by simp [h0.2.1, hm.2.1], fun j => ?_⟩
      rw [at0_zipWith', at0_zipWith', h0.1, h0.2.1, hm.1, hm.2.1]
      split_ifs with hj
      · push_cast
        exact ⟨max_le (h0.2.2 j).1 (hm.2.2 j).1, le_min (h0.2.2 j).2 (hm.2.2 j).2⟩
      · rw [at0_out (x := node vals (i + 1)) (by omega)]; simp
    · exact hB k
  · rw [nodeB_modify _ _ _ _ (by simp)]
    split_ifs with hk
    · subst hk; simp [h0.1, hm.1]
    · rfl

/-- **The boxes found by going back hold the values of the nodes.** -/
theorem ranges_inv {ops : Array GOp} {vals : Array (Array ℝ)} (hR : Run ops vals) {bs : Boxes}
    (hB : Inv bs vals) (hO : OkAll ops bs) :
    Inv (ranges ops (tabOf ops) bs) vals ∧ OkAll ops (ranges ops (tabOf ops) bs) := by
  unfold ranges
  have hl : ∀ i ∈ List.range ops.size, i < ops.size := fun i h => List.mem_range.1 h
  generalize List.range ops.size = is at hl
  induction is generalizing bs with
  | nil => exact ⟨hB, hO⟩
  | cons i is ih =>
    simp only [List.foldl_cons]
    obtain ⟨a1, a2⟩ := again_inv hR hB hO (hl i (by simp))
    have a3 := okAll_of_size hO a2
    have hn := narrowNode_inv hR a1 a3 (i := i + 1) (hl i (by simp))
      (wanted ops (again ops bs i) (i + 1))
    split
    · exact ih hn.1 (okAll_of_size a3 hn.2) fun k h => hl k (by simp [h])
    · exact ih hn.1 (okAll_of_size a3 hn.2) fun k h => hl k (by simp [h])
    · exact ih a1 a3 fun k h => hl k (by simp [h])

/-! ### The values of the nodes -/

lemma node_push (vals : Array (Array ℝ)) (v : Array ℝ) (k : ℕ) :
    node (vals.push v) k = if k = vals.size then v else node vals k := by
  simp only [node, Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split_ifs <;> rfl

/-- An operation reads its nodes only. -/
lemma evalR_congr {vals vals' : Array (Array ℝ)} (op : GOp)
    (h : ∀ s ∈ reads op, node vals s = node vals' s) : op.evalR vals = op.evalR vals' := by
  cases op <;> simp only [reads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h <;> simp only [GOp.evalR, h]

lemma foldl_node (ops : List GOp) : ∀ (vals : Array (Array ℝ)),
    (ops.foldl (fun vals op => vals.push (op.evalR vals)) vals).size = vals.size + ops.length ∧
      ∀ k < vals.size, node (ops.foldl (fun vals op => vals.push (op.evalR vals)) vals) k =
        node vals k := by
  induction ops with
  | nil => intro vals; exact ⟨rfl, fun _ _ => rfl⟩
  | cons op ops ih =>
    intro vals
    obtain ⟨h1, h2⟩ := ih (vals.push (op.evalR vals))
    simp only [List.foldl_cons, List.length_cons]
    refine ⟨by rw [h1, Array.size_push]; omega, fun k hk => ?_⟩
    rw [h2 k (by rw [Array.size_push]; omega), node_push, ite_eq_right (by omega)]

/-- **The run of a well-formed graph.** -/
theorem run_gRun {ops : Array GOp} (h : wellFormed ops = true) (x : Array ℝ) :
    Run ops (gRun ops.toList x) := by
  simp only [wellFormed, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  refine ⟨fun i hi => ?_, h⟩
  have hi' : i < ops.toList.length := by simpa using hi
  have hsplit : ops.toList = ops.toList.take i ++ ops.toList[i] :: ops.toList.drop (i + 1) := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  have hop : ops.getD i default = ops.toList[i] := by
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]
  set pre := (ops.toList.take i).foldl (fun vals op => vals.push (op.evalR vals)) #[x] with hpre
  have hsize : pre.size = i + 1 := by
    rw [hpre, (foldl_node _ _).1, List.length_take, min_eq_left hi'.le]; simp [Nat.add_comm]
  have hrun : gRun ops.toList x = (ops.toList.drop (i + 1)).foldl
      (fun vals op => vals.push (op.evalR vals)) (pre.push ((ops.toList[i]).evalR pre)) := by
    unfold gRun
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons]
  have hnode := (foldl_node (ops.toList.drop (i + 1))
    (pre.push ((ops.toList[i]).evalR pre))).2
  rw [← hrun] at hnode
  rw [hnode (i + 1) (by simp [hsize]), node_push, hsize, ite_eq_left rfl, hop]
  refine evalR_congr _ fun s hs => ?_
  have := h i hi s (by rw [hop]; exact hs)
  rw [hnode s (by simp [hsize]; omega), node_push, hsize, ite_eq_right (by omega)]

lemma gBoxes_ok (ops : List GOp) : ∀ (r : Bool × Boxes),
    (ops.foldl (fun (r : Bool × Boxes) op => (r.1 && op.ok r.2, r.2.push (op.box r.2))) r).1 =
      true → r.1 = true := by
  induction ops with
  | nil => intro r h; exact h
  | cons op ops ih =>
    intro r h
    have := ih _ h
    simp only [Bool.and_eq_true] at this
    exact this.1

lemma nodeB_push (bs : Boxes) (b : Array ℚ × Array ℚ) (k : ℕ) :
    nodeB (bs.push b) k = if k = bs.size then b else nodeB bs k := by
  simp only [nodeB, Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split_ifs <;> rfl

lemma foldl_nodeB (ops : List GOp) : ∀ (r : Bool × Boxes),
    (ops.foldl (fun (r : Bool × Boxes) op => (r.1 && op.ok r.2, r.2.push (op.box r.2))) r).2.size =
      r.2.size + ops.length ∧
      ∀ k < r.2.size, nodeB (ops.foldl (fun (r : Bool × Boxes) op =>
        (r.1 && op.ok r.2, r.2.push (op.box r.2))) r).2 k = nodeB r.2 k := by
  induction ops with
  | nil => intro r; exact ⟨rfl, fun _ _ => rfl⟩
  | cons op ops ih =>
    intro r
    obtain ⟨h1, h2⟩ := ih (r.1 && op.ok r.2, r.2.push (op.box r.2))
    simp only [List.foldl_cons, List.length_cons]
    refine ⟨by rw [h1, Array.size_push]; omega, fun k hk => ?_⟩
    rw [h2 k (by rw [Array.size_push]; omega), nodeB_push, ite_eq_right (by omega)]

lemma ok_congr {bs bs' : Boxes} (op : GOp) (h : ∀ s ∈ reads op, nodeB bs s = nodeB bs' s) :
    op.ok bs = op.ok bs' := by
  cases op <;> simp only [reads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h <;> simp only [GOp.ok, h]

/-- Interval propagation checks the conditions of every operation. -/
theorem okAll_gBoxes {ops : Array GOp} (hw : wellFormed ops = true) {l u : Array ℚ}
    (h : (gBoxes ops.toList l u).1 = true) : OkAll ops (gBoxes ops.toList l u).2 := by
  simp only [wellFormed, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hw
  intro i hi
  have hi' : i < ops.toList.length := by simpa using hi
  have hsplit : ops.toList = ops.toList.take i ++ ops.toList[i] :: ops.toList.drop (i + 1) := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  have hop : ops.getD i default = ops.toList[i] := by
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]
  set f := fun (r : Bool × Boxes) (op : GOp) => (r.1 && op.ok r.2, r.2.push (op.box r.2)) with hf
  set pre := (ops.toList.take i).foldl f (true, #[(l, u)]) with hpre
  have hsize : pre.2.size = i + 1 := by
    rw [hpre, (foldl_nodeB _ _).1, List.length_take, min_eq_left hi'.le]; simp [Nat.add_comm]
  have hrun : gBoxes ops.toList l u = (ops.toList.drop (i + 1)).foldl f (f pre ops.toList[i]) := by
    unfold gBoxes
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons]
  have h1 := gBoxes_ok (ops.toList.drop (i + 1)) (f pre ops.toList[i]) (by rw [← hrun]; exact h)
  have h2 := (foldl_nodeB (ops.toList.drop (i + 1)) (f pre ops.toList[i])).2
  rw [← hrun] at h2
  simp only [hf, Bool.and_eq_true] at h1
  rw [hop, ← h1.2]
  refine ok_congr _ fun s hs => ?_
  have := hw i hi s (by rw [hop]; exact hs)
  rw [h2 s (by simp only [hf, Array.size_push, hsize]; omega)]
  simp only [hf]
  rw [nodeB_push, ite_eq_right (by omega)]

/-! ### The claims -/

/-- `Σ c_i y_i` for rational weights and a real vector. -/
noncomputable def dotR (c : List ℚ) (y : Array ℝ) : ℝ := rowL 0 c y

/-- **A claim of `any` holds** for the real input `x` and output `y`: `a · x + c · y ≤ d` (`<` when
it is strict). -/
def Holds (v : AnyClaim) (x y : Array ℝ) : Prop :=
  if v.strict then dotR v.a x + dotR v.c y < v.d else dotR v.a x + dotR v.c y ≤ v.d

lemma rowV_toArray (c : List ℚ) (y : Array ℝ) : rowV c.toArray y = dotR c y := by
  rw [← rowL_toList]; rfl

lemma dotR_neg : ∀ (c : List ℚ) (j : ℕ) (y : Array ℝ), rowL j (c.map (- ·)) y = -rowL j c y
  | [], _, _ => by simp [rowL]
  | a :: c, j, y => by
    simp only [List.map_cons, rowL, dotR_neg c]; push_cast; ring

lemma rowL_axpy (d : ℚ) : ∀ (ws acc : List ℚ) (j : ℕ) (y : Array ℝ),
    rowL j (Farkas.axpy d ws acc) y = rowL j acc y + d * rowL j ws y
  | [], acc, j, y => by simp [Farkas.axpy, rowL]
  | w :: ws, [], j, y => by
    simp only [Farkas.axpy, rowL, rowL_axpy d ws []]; push_cast; ring
  | w :: ws, a :: as, j, y => by
    simp only [Farkas.axpy, rowL, rowL_axpy d ws as]; push_cast; ring

lemma combo_rowL (y : Array ℝ) : ∀ qs : List (ℚ × List ℚ × ℚ),
    dotR (Farkas.combo qs).1 y = (qs.map fun q => (q.1 : ℝ) * dotR q.2.1 y).sum ∧
      ((Farkas.combo qs).2 : ℝ) = (qs.map fun q => (q.1 : ℝ) * q.2.2).sum
  | [] => by simp [Farkas.combo, dotR, rowL]
  | q :: qs => by
    obtain ⟨h1, h2⟩ := combo_rowL y qs
    simp only [Farkas.combo, List.map_cons, List.sum_cons]
    refine ⟨?_, by push_cast; rw [h2]⟩
    rw [dotR, rowL_axpy, ← dotR, h1]; unfold dotR; ring

lemma sumR_nonpos {l : List ℝ} (h : ∀ y ∈ l, y ≤ 0) : l.sum ≤ 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons]
    linarith [h a (by simp), ih fun y hy => h y (by simp [hy])]

lemma sumR_neg {l : List ℝ} (h : ∀ y ∈ l, y ≤ 0) (h' : ∃ y ∈ l, y < 0) : l.sum < 0 := by
  induction l with
  | nil => simp at h'
  | cons a l ih =>
    rw [List.sum_cons]
    have ha := h a (by simp)
    have hl : l.sum ≤ 0 := sumR_nonpos fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨y, hy, hy'⟩ := h'
    rcases List.mem_cons.1 hy with rfl | hy
    · linarith
    · linarith [ih (fun y hy => h y (by simp [hy])) ⟨y, hy, hy'⟩]

variable {Q : Query}

/-- What a passing leaf proves. -/
lemma oblOk_claim {vals : Array (Array ℝ)} (hR : Run Q.ops vals) {bs : Boxes} (hB : Inv bs vals)
    (hO : OkAll Q.ops bs) {k : ℕ} {L : Leaf} (h : oblOk Q (tabOf Q.ops) (bs, some k, L) = true) :
    dotR (Q.claims.getD k ([], 0)).1 (node vals Q.ops.size) ≤ (Q.claims.getD k ([], 0)).2 := by
  simp only [oblOk, decide_eq_true_eq] at h
  have h1 := nodeLow_le hR hB hO L.slopes le_rfl (Q.claims.getD k ([], 0)).2
    ((Q.claims.getD k ([], 0)).1.map (- ·)).toArray #[]
  rw [rowV_empty, rowV_toArray, dotR, dotR_neg] at h1
  have h2 : (0 : ℝ) ≤ (claimLow Q (tabOf Q.ops) bs L (Q.claims.getD k ([], 0)).1
    (Q.claims.getD k ([], 0)).2 : ℚ) := by exact_mod_cast h
  unfold claimLow at h2
  unfold dotR
  linarith

lemma oblOk_any {vals : Array (Array ℝ)} (hR : Run Q.ops vals) {bs : Boxes} (hB : Inv bs vals)
    (hO : OkAll Q.ops bs) {L : Leaf} (h : oblOk Q (tabOf Q.ops) (bs, none, L) = true)
    (hV : ∀ v ∈ Q.any, ¬ Holds v (node vals 0) (node vals Q.ops.size)) : False := by
  simp only [oblOk, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨hw, hr⟩ := h
  set y := node vals Q.ops.size
  set x := node vals 0
  let val : ℚ × AnyClaim → ℝ := fun q => (q.1 : ℝ) * (q.2.d - dotR q.2.c y - dotR q.2.a x)
  have hlow : (anyLow Q (tabOf Q.ops) bs L : ℝ) ≤ ((L.weights.zip Q.any).map val).sum := by
    have h1 := nodeLow_le hR hB hO L.slopes le_rfl
      (Farkas.combo ((L.weights.zip Q.any).map fun q => (q.1, q.2.c, q.2.d))).2
      ((Farkas.combo ((L.weights.zip Q.any).map fun q => (q.1, q.2.c, q.2.d))).1.map
        (- ·)).toArray
      ((Farkas.combo ((L.weights.zip Q.any).map fun q => (q.1, q.2.a, 0))).1.map (- ·)).toArray
    rw [rowV_toArray, rowV_toArray, dotR, dotR, dotR_neg, dotR_neg, ← dotR, ← dotR,
      (combo_rowL _ _).1, (combo_rowL _ _).1, (combo_rowL y _).2] at h1
    refine h1.trans (le_of_eq ?_)
    induction L.weights.zip Q.any with
    | nil => simp
    | cons q qs ih =>
      simp only [List.map_cons, List.sum_cons, val] at ih ⊢
      linarith
  have hb : ∀ q ∈ L.weights.zip Q.any, val q ≤ 0 ∧ (0 < q.1 → q.2.strict = false → val q < 0) := by
    intro q hq
    have hq' := List.of_mem_zip (show (q.1, q.2) ∈ _ from hq)
    have hb := hV _ hq'.2
    have h0 : (0 : ℝ) ≤ q.1 := by exact_mod_cast hw _ hq'.1
    unfold Holds at hb
    cases hs : q.2.strict
    · simp only [hs, Bool.false_eq_true, ite_false, not_le] at hb
      exact ⟨mul_nonpos_of_nonneg_of_nonpos h0 (by linarith),
        fun h1 _ => mul_neg_of_pos_of_neg (by exact_mod_cast h1) (by linarith)⟩
    · simp only [hs, ite_true, not_lt] at hb
      exact ⟨mul_nonpos_of_nonneg_of_nonpos h0 (by linarith), fun _ h' => absurd h' (by simp)⟩
  have hall : ∀ y ∈ (L.weights.zip Q.any).map val, y ≤ 0 := by
    intro y hy
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
    exact (hb q hq).1
  rcases hr with hr | ⟨hr, q, hq, hq1, hq2⟩
  · have : (0 : ℝ) < (anyLow Q (tabOf Q.ops) bs L : ℚ) := by exact_mod_cast hr
    linarith [sumR_nonpos hall]
  · have : (0 : ℝ) ≤ (anyLow Q (tabOf Q.ops) bs L : ℚ) := by exact_mod_cast hr
    linarith [sumR_neg hall ⟨val q, List.mem_map.2 ⟨q, hq, rfl⟩,
      (hb q hq).2 hq1 (by simpa using hq2)⟩]

lemma obls_sound {vals : Array (Array ℝ)} (hR : Run Q.ops vals)
    (hV : ∀ v ∈ Q.any, ¬ Holds v (node vals 0) (node vals Q.ops.size)) :
    ∀ (t : Tree) (bs : Boxes), Inv bs vals → OkAll Q.ops bs →
      (∀ o ∈ obls Q (tabOf Q.ops) bs t, oblOk Q (tabOf Q.ops) o = true) →
        Q.any = [] ∧ ∀ k < Q.claims.length,
          dotR (Q.claims.getD k ([], 0)).1 (node vals Q.ops.size) ≤ (Q.claims.getD k ([], 0)).2
  | .leaf ls, bs, hB, hO, h => by
    rw [obls] at h
    split_ifs at h with ha
    · refine ⟨List.isEmpty_iff.1 ha, fun k hk => ?_⟩
      exact oblOk_claim hR hB hO (h _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩))
    · exact (oblOk_any hR hB hO (h _ (List.mem_singleton.2 rfl)) hV).elim
  | .split i j v t0 t1, bs, hB, hO, h => by
    rw [obls] at h
    have hx := (hB i).2.2 j
    rcases le_total (at0 (node vals i) j) (v : ℝ) with hv | hv
    · exact obls_sound hR hV t0 _ (narrow_inv hB ⟨hx.1, hv⟩)
        (okAll_of_size hO (narrow_size _ _ _ _)) fun o ho => h o (List.mem_append_left _ ho)
    · exact obls_sound hR hV t1 _ (narrow_inv hB ⟨hv, hx.2⟩)
        (okAll_of_size hO (narrow_size _ _ _ _)) fun o ho => h o (List.mem_append_right _ ho)
  | .ranges t, bs, hB, hO, h => by
    obtain ⟨h1, h2⟩ := ranges_inv hR hB hO
    exact obls_sound hR hV t _ h1 h2 h

/-- What a passing check says of a real input of the box that breaks every claim of `any`. -/
lemma check_sound {t : Tree} (h : check Q t = true) {x : Array ℝ} (hx : BoxA Q.lo Q.hi x)
    (hV : ∀ v ∈ Q.any, ¬ Holds v x (gEval Q.ops.toList x)) :
    Q.any = [] ∧ ∀ k < Q.claims.length,
      dotR (Q.claims.getD k ([], 0)).1 (gEval Q.ops.toList x) ≤ (Q.claims.getD k ([], 0)).2 := by
  simp only [check, Bool.and_eq_true, Par.all_eq, List.all_eq_true] at h
  obtain ⟨⟨hw, hok⟩, hall⟩ := h
  have hR := run_gRun hw x
  have hB : Inv (gBoxes Q.ops.toList Q.lo Q.hi).2 (gRun Q.ops.toList x) := by
    refine gRun_mem Q.ops.toList #[x] (true, #[(Q.lo, Q.hi)]) rfl (fun i => ?_) hok
    unfold nodeB node
    rcases i with _ | i
    · simpa using hx
    · simpa using boxA_empty
  have h0 : node (gRun Q.ops.toList x) 0 = x := by
    have := (foldl_node Q.ops.toList #[x]).2 0 (by simp)
    exact this.trans (by simp [node])
  have hn : gEval Q.ops.toList x = node (gRun Q.ops.toList x) Q.ops.size := by simp [gEval]
  rw [hn] at hV ⊢
  exact obls_sound hR (by rw [h0]; exact hV) t _ hB (okAll_gBoxes hw hok) hall

/-- **If the check passes, every real input of the box meets every claim**: `c · y ≤ d` for each
claim `(c, d)` and the output `y` of the network over the real numbers. With claims in `any`, see
`sound_any`. -/
theorem sound_all {t : Tree} (h : check Q t = true) (ha : Q.any = []) {x : Array ℝ}
    (hx : BoxA Q.lo Q.hi x) : ∀ cd ∈ Q.claims, dotR cd.1 (gEval Q.ops.toList x) ≤ cd.2 := by
  intro cd hcd
  have := (check_sound h hx (by simp [ha])).2
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hcd
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] using this k hk

/-- **If the check passes, every real input of the box meets at least one of the claims `any`**,
when there are some: `a · x + c · y ≤ d` (`<` for a strict claim). Which one may depend on the
input. -/
theorem sound_any {t : Tree} (h : check Q t = true) (ha : Q.any ≠ []) {x : Array ℝ}
    (hx : BoxA Q.lo Q.hi x) : ∃ v ∈ Q.any, Holds v x (gEval Q.ops.toList x) := by
  by_contra hV
  push Not at hV
  exact ha (check_sound h hx hV).1

end GraphProof

end NeuralNet

end Englib
