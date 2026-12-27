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
public import Englib.Core.NeuralNet.ProductLine
public import Englib.Core.NeuralNet.SmoothLine
public import Englib.Core.NeuralNet.SoftmaxLine
public import Englib.Core.NeuralNet.Sweep
public import Englib.Core.Share

/-!
# Properties of network graphs proved by case splits and backward bounds

`Englib.Core.NeuralNet.Farkas` proves linear properties of dense ReLU networks by a tree of case
splits with backward linear bounds. This module does it for network graphs
(`Englib.Core.NeuralNet.Graph`): convolutions, batch normalisations, residual connections, max
pooling, leaky ReLUs, the smooth activations, and products of two nodes (attention, bilinear and
polynomial models). The network has its value over the real numbers,
and the input is any real vector of the box.

**The method.** A linear form in the output is carried back, operation by operation, to the input
(`goBack`): it stays a lower bound at each step, for the coefficients that each node has gathered.
- An affine map gives its rows; a sum passes its coefficients to both terms.
- A leaky ReLU `f` (the ReLU has slope 0): `A f(z) ≥ d z + k` on the interval of `z`, for **any**
  slope `d` and the best constant `k` (`leakyConst_le`).
- A maximum with a coefficient at least 0 is at least one of its entries; with one below 0 it is at
  most the greatest upper end, or the entry that dominates the others.
- The sigmoid and tanh lie between two lines (`Englib.Core.NeuralNet.SmoothLine`).
- So do the exponential, the reciprocal on an interval that leaves out 0, the sine and the cosine.
- A product of two nodes is above a plane `d x + e y + k`, for **any** slopes `d` and `e` and the
  best `k`, at a corner of the box (`ProductLine.mulConst_le`); a square is above a line.
- The softmax uses the box of its output, or planes (`SoftmaxLine.plane_le`).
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

neural network, convolution, residual network, max pooling, attention, product, bound propagation,
branch and bound

## Summary

- Contents: linear properties of network graphs (convolutions, residual connections, pooling,
  products, attention), proved by case splits and backward linear bounds
- Results: **a passing check proves the property for every real input of the box**
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace GraphProof

open Farkas (AnyClaim)
open SmoothLine (Lines sigLines_mem tanhLines_mem expLines_mem recipLines_mem sinLines_mem
  cosLines_mem)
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

lemma affineRows_spec (R : ℕ → Array (ℕ × ℤ)) {x : Array ℝ} : ∀ (As : List ℤ) (i : ℕ)
    (acc : Array ℤ), x.size ≤ acc.size → rowI (affineRows R i As acc) x = rowI acc x +
      ∑ t ∈ range As.length, (As.getD t 0 : ℝ) * sdotI (R (i + t)).toList x
  | [], i, acc, _ => by simp [affineRows]
  | A :: As, i, acc, h => by
    have hs : ∀ t, i + 1 + t = i + (t + 1) := fun t => by ring
    rw [affineRows, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
    split_ifs with hA
    · rw [affineRows_spec R As _ _ h, hA]; simp only [hs]; push_cast; ring
    · obtain ⟨h1, h2⟩ := rowAdd_spec A (R i) h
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

/-- What `sameWs` compares. -/
lemma same_ws {a b : Array (ℕ × ℚ)} (h : sameWs a b = true) : a.map (·.2) = b.map (·.2) := by
  obtain ⟨h1, h2⟩ := Array.isEqv_iff_rel.1 h
  refine Array.ext (by simpa using h1) fun i h3 h4 => ?_
  simpa using h2 i (by simpa using h3)

/-- What `sameIx` compares. -/
lemma same_ix {a b : Array (ℕ × ℚ)} (h : sameIx a b = true) : a.map (·.1) = b.map (·.1) := by
  obtain ⟨h1, h2⟩ := Array.isEqv_iff_rel.1 h
  refine Array.ext (by simpa using h1) fun i h3 h4 => ?_
  simpa using h2 i (by simpa using h3)

lemma lcmTo_eq (D d : ℕ) : lcmTo D d = D.lcm d := by
  unfold lcmTo
  split_ifs with h
  · exact (Nat.lcm_eq_left (Nat.dvd_of_mod_eq_zero h)).symm
  · rfl

/-- The common denominator of sparse rows: above 0, and a multiple of each denominator. -/
lemma rowsDen_spec (rows : Array (Array (ℕ × ℚ))) :
    0 < rowsDen rows ∧ ∀ row ∈ rows.toList, ∀ p ∈ row.toList, p.2.den ∣ rowsDen rows := by
  have hf : ∀ row : Array (ℕ × ℚ), row.foldl (fun D p => D.lcm p.2.den) 1 =
      (row.map (·.2)).foldl (fun D w => D.lcm w.den) 1 := fun row => by rw [Array.foldl_map]
  have h1 : rowsDen rows = (rows.toList.map fun row : Array (ℕ × ℚ) =>
      row.foldl (fun D p => D.lcm p.2.den) 1).foldl Nat.lcm 1 := by
    unfold rowsDen
    simp only [show lcmTo = Nat.lcm from funext fun D => funext fun d => lcmTo_eq D d]
    rw [Share.map_eq fun a b h => by rw [hf, hf, same_ws h],
      ← Array.foldl_toList, Array.toList_map]
  have inner : ∀ row : Array (ℕ × ℚ), 0 < row.foldl (fun D p => D.lcm p.2.den) 1 ∧
      ∀ p ∈ row.toList, p.2.den ∣ row.foldl (fun D p => D.lcm p.2.den) 1 := by
    intro row
    rw [hf, ← Array.foldl_toList]
    exact ⟨lcm_pos_of _ 1 one_pos, fun p hp =>
      (Farkas.dvd_foldl_lcm (fun w : ℚ => w.den) _ 1).2 p.2
        (by simpa using ⟨p.1, by simpa using hp⟩)⟩
  have hl : ∀ (l : List ℕ) (D : ℕ), (0 < D → (∀ n ∈ l, 0 < n) → 0 < l.foldl Nat.lcm D) ∧
      D ∣ l.foldl Nat.lcm D ∧ ∀ n ∈ l, n ∣ l.foldl Nat.lcm D := by
    intro l
    induction l with
    | nil => simp
    | cons n l ih =>
      intro D
      obtain ⟨i1, i2, i3⟩ := ih (D.lcm n)
      refine ⟨fun h hn => i1 (Nat.lcm_pos h (hn n (by simp))) fun m hm => hn m (by simp [hm]),
        (Nat.dvd_lcm_left _ _).trans i2, fun m hm => ?_⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · exact (Nat.dvd_lcm_right _ _).trans i2
      · exact i3 m hm
  rw [h1]
  refine ⟨?_, fun row hr p hp => ((inner row).2 p hp).trans
    ((hl _ 1).2.2 _ (List.mem_map_of_mem (f := fun row : Array (ℕ × ℚ) =>
      row.foldl (fun D p => D.lcm p.2.den) 1) hr))⟩
  refine (hl _ 1).1 one_pos fun n hn => ?_
  obtain ⟨row, -, rfl⟩ := List.mem_map.1 hn
  exact (inner row).1

@[simp] lemma intRows_size (s : ℕ) (rows : Array (Array (ℕ × ℚ))) (b : Array ℚ) :
    (intRows (.affine s rows b)).size = rows.size := by
  unfold intRows; dsimp only; split_ifs <;> rfl

lemma intRows_den (s : ℕ) (rows : Array (Array (ℕ × ℚ))) (b : Array ℚ) :
    (intRows (.affine s rows b)).den = rowsDen rows := by
  unfold intRows; dsimp only; split_ifs <;> rfl

lemma intRows_abs (s : ℕ) (rows : Array (Array (ℕ × ℚ))) (b : Array ℚ) :
    (intRows (.affine s rows b)).abs = rowsAbs (rowsDen rows) rows := by
  unfold intRows; dsimp only; split_ifs <;> rfl

/-- A row is the same, kept or not. -/
lemma intRows_get (s : ℕ) (rows : Array (Array (ℕ × ℚ))) (b : Array ℚ) (j : ℕ) :
    (intRows (.affine s rows b)).row j = overRow (rowsDen rows) (rows.getD j #[]) := by
  unfold intRows
  dsimp only
  split_ifs
  · rfl
  · by_cases h : j < rows.size <;> simp [Array.getD_eq_getD_getElem?, h, overRow]

/-- `each` is a plain map, on one core or on several. -/
lemma each_eq {α : Type} (T : IRows) (n : ℕ) (f : ℕ → α) :
    T.each n f = (Array.range (min T.size n)).map f := by
  unfold IRows.each
  split_ifs
  · rw [Par.map_eq]; apply Array.toList_inj.1; simp
  · rfl

/-- The size of a weight over `D` is at most that of the integer above it. -/
lemma overDen_le (D : ℕ) (w : ℚ) :
    (Farkas.overDen D w).natAbs ≤ D * (w.num.natAbs / w.den + 1) := by
  have h1 : w.num.natAbs ≤ w.den * (w.num.natAbs / w.den + 1) :=
    (Nat.lt_mul_div_succ _ w.den_pos).le
  calc (Farkas.overDen D w).natAbs = w.num.natAbs * (D / w.den) := by
        rw [Farkas.overDen, Int.natAbs_mul, Int.natAbs_natCast]
    _ ≤ w.den * (w.num.natAbs / w.den + 1) * (D / w.den) := Nat.mul_le_mul_right _ h1
    _ = w.den * (D / w.den) * (w.num.natAbs / w.den + 1) := by ring
    _ ≤ D * (w.num.natAbs / w.den + 1) := Nat.mul_le_mul_right _ (Nat.mul_div_le D w.den)

/-- `abs` bounds the sum of the sizes of the integers of each row. -/
lemma absRow_le (op : GOp) (j : ℕ) : Sweep.absRow ((intRows op).row j) ≤ (intRows op).abs := by
  cases op with
  | affine s rows b =>
    rw [intRows_get, intRows_abs]
    by_cases h : j < rows.size
    swap
    · simp [Array.getD_eq_getD_getElem?, h, overRow, Sweep.absRow]
    generalize rowsDen rows = D
    have hf : ∀ row : Array (ℕ × ℚ), row.foldl (fun s p => s + (p.2.num.natAbs / p.2.den + 1)) 0 =
        (row.map (·.2)).foldl (fun s w => s + (w.num.natAbs / w.den + 1)) 0 :=
      fun row => by rw [Array.foldl_map]
    have one : ∀ (ps : List (ℕ × ℚ)) (s t : ℕ), s ≤ D * t →
        ps.foldl (fun s p => s + (Farkas.overDen D p.2).natAbs) s ≤
          D * ps.foldl (fun s p => s + (p.2.num.natAbs / p.2.den + 1)) t := by
      intro ps
      induction ps with
      | nil => exact fun s t h => h
      | cons p ps ih => exact fun s t h => ih _ _ (by
          rw [Nat.mul_add]; exact Nat.add_le_add h (overDen_le D p.2))
    unfold rowsAbs
    rw [Share.map_eq fun a b h => by rw [hf, hf, same_ws h], ← Array.foldl_toList]
    have := (Sweep.le_foldl_max id (rows.map fun row : Array (ℕ × ℚ) => row.foldl (fun s p =>
      s + (p.2.num.natAbs / p.2.den + 1)) 0).toList 0).2
        (rows[j].foldl (fun s p => s + (p.2.num.natAbs / p.2.den + 1)) 0)
        (by simpa using ⟨rows[j], by simp, rfl⟩)
    refine le_trans ?_ (Nat.mul_le_mul_left D this)
    rw [show rows.getD j #[] = rows[j] by simp [Array.getD_eq_getD_getElem?, h], overRow,
      Sweep.absRow, Array.foldl_map, ← Array.foldl_toList, ← Array.foldl_toList]
    exact one _ 0 0 (Nat.zero_le _)
  | _ => simp [intRows, Sweep.absRow]

/-- A row of integers over the common denominator. -/
lemma intRows_row (s : ℕ) (rows : Array (Array (ℕ × ℚ))) (b : Array ℚ) (x : Array ℝ) :
    (intRows (.affine s rows b)).size = rows.size ∧ 0 < (intRows (.affine s rows b)).den ∧
      ∀ i (hi : i < rows.size),
        sdotI ((intRows (.affine s rows b)).row i).toList x =
          (intRows (.affine s rows b)).den * sdotR rows[i] x := by
  obtain ⟨h1, h2⟩ := rowsDen_spec rows
  refine ⟨by simp, by rwa [intRows_den], fun i hi => ?_⟩
  rw [intRows_get, intRows_den]
  generalize rowsDen rows = D at h1 h2 ⊢
  have hrow := h2 rows[i] (by simp)
  rw [sdotR_eq]
  have : rows.getD i #[] = rows[i] := by
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]
  rw [this, overRow, Array.toList_map]
  generalize rows[i].toList = ps at hrow
  induction ps with
  | nil => simp [sdotI]
  | cons p ps ih =>
    have e : (Farkas.overDen D p.2 : ℝ) = (p.2 : ℝ) * D := by
      exact_mod_cast Farkas.overDen_eq h1 (hrow p (by simp))
    have := ih fun q hq => hrow q (by simp [hq])
    simp only [sdotI, List.map_cons, List.sum_cons, List.map_map] at this ⊢
    rw [this, e]; ring

/-! ### Boxes on a grid -/

lemma dn_le (k : ℕ) (x : ℚ) : (dn k x : ℝ) ≤ x * 2 ^ k := by
  have h : (dn k x : ℚ) ≤ x * 2 ^ k := by
    have hd : (0 : ℤ) < x.den := by exact_mod_cast x.den_pos
    have hd' : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
    have h1 : dn k x * x.den ≤ x.num * 2 ^ k := Int.ediv_mul_le _ hd.ne'
    have h2 : (dn k x : ℚ) * x.den ≤ x.num * 2 ^ k := by exact_mod_cast h1
    calc (dn k x : ℚ) = dn k x * x.den / x.den := by field_simp
      _ ≤ x.num * 2 ^ k / x.den := by gcongr
      _ = x * 2 ^ k := by conv_rhs => rw [← Rat.num_div_den x]
                          ring
  exact_mod_cast h

lemma le_up (k : ℕ) (x : ℚ) : (x : ℝ) * 2 ^ k ≤ up k x := by
  have := dn_le k (-x)
  unfold up
  push_cast at this ⊢
  linarith

lemma two_pow_pos (k : ℕ) : (0 : ℝ) < 2 ^ k := by positivity

lemma ofGrid_cast (n : ℤ) : ((ofGrid n : ℚ) : ℝ) = n / 2 ^ gridBits := by
  unfold ofGrid; push_cast; rfl

/-- The value of a row of integers. -/
lemma sdotI_cons (p : ℕ × ℤ) (ps : List (ℕ × ℤ)) (x : Array ℝ) :
    sdotI (p :: ps) x = p.2 * at0 x p.1 + sdotI ps x := by simp [sdotI]

/-- **The bounds of a row of integers**: its value lies between the first two sums, and the third
bounds the sum of the sizes of its terms. -/
lemma rowSums_spec {L U M : Array ℤ} {x : Array ℝ} {g : ℝ}
    (h : ∀ j, ((at0 L j : ℤ) : ℝ) ≤ at0 x j * g ∧ at0 x j * g ≤ ((at0 U j : ℤ) : ℝ))
    (row : Array (ℕ × ℤ)) :
    ((rowSums L U M row).1 : ℝ) ≤ sdotI row.toList x * g ∧
      sdotI row.toList x * g ≤ (rowSums L U M row).2.1 ∧
      (rowSums L U M row).2.2 = (row.toList.map fun p => |p.2| * at0 M p.1).sum := by
  unfold rowSums
  rw [← Array.foldl_toList]
  suffices key : ∀ (ps : List (ℕ × ℤ)) (s : ℤ × ℤ × ℤ),
      let r := ps.foldl (fun s p =>
        if 0 ≤ p.2 then
          (s.1 + p.2 * at0 L p.1, s.2.1 + p.2 * at0 U p.1, s.2.2 + p.2 * at0 M p.1)
        else (s.1 + p.2 * at0 U p.1, s.2.1 + p.2 * at0 L p.1, s.2.2 - p.2 * at0 M p.1)) s
      (r.1 : ℝ) ≤ s.1 + sdotI ps x * g ∧ s.2.1 + sdotI ps x * g ≤ r.2.1 ∧
        r.2.2 = s.2.2 + (ps.map fun p => |p.2| * at0 M p.1).sum by
    have := key row.toList (0, 0, 0)
    simpa using this
  intro ps
  induction ps with
  | nil => intro s; simp [sdotI]
  | cons p ps ih =>
    intro s
    obtain ⟨h1, h2⟩ := h p.1
    simp only [List.foldl_cons, sdotI_cons, List.map_cons, List.sum_cons]
    split_ifs with hp
    · obtain ⟨i1, i2, i3⟩ := ih (s.1 + p.2 * at0 L p.1, s.2.1 + p.2 * at0 U p.1,
        s.2.2 + p.2 * at0 M p.1)
      have hp' : (0 : ℝ) ≤ p.2 := by exact_mod_cast hp
      have e1 := mul_le_mul_of_nonneg_left h1 hp'
      have e2 := mul_le_mul_of_nonneg_left h2 hp'
      push_cast at i1 i2
      refine ⟨by linarith, by linarith, ?_⟩
      rw [i3, abs_of_nonneg hp]; ring
    · obtain ⟨i1, i2, i3⟩ := ih (s.1 + p.2 * at0 U p.1, s.2.1 + p.2 * at0 L p.1,
        s.2.2 - p.2 * at0 M p.1)
      have hp' : (p.2 : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 hp).le
      have e1 := mul_le_mul_of_nonpos_left h1 hp'
      have e2 := mul_le_mul_of_nonpos_left h2 hp'
      push_cast at i1 i2
      refine ⟨by linarith, by linarith, ?_⟩
      rw [i3, abs_of_neg (not_le.1 hp)]; ring

lemma ediv_le {a D : ℤ} (hD : 0 < D) : ((a / D : ℤ) : ℝ) ≤ a / D := by
  rw [le_div_iff₀ (by exact_mod_cast hD)]
  exact_mod_cast Int.ediv_mul_le a hD.ne'

lemma le_neg_ediv {a D : ℤ} (hD : 0 < D) : (a : ℝ) / D ≤ ((-((-a) / D) : ℤ) : ℝ) := by
  have := ediv_le (a := -a) hD
  push_cast at this ⊢
  rw [neg_div] at this
  linarith

/-- The box of a vector, on the grid. -/
lemma grid_box {l u : Array ℚ} {x : Array ℝ} (hx : BoxA l u x) (j : ℕ) :
    ((at0 (l.map (dn gridBits)) j : ℤ) : ℝ) ≤ at0 x j * 2 ^ gridBits ∧
      at0 x j * 2 ^ gridBits ≤ ((at0 (u.map (up gridBits)) j : ℤ) : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := hx
  rw [at0_map, at0_map]
  have hp := two_pow_pos gridBits
  by_cases hj : j < x.size
  · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    exact ⟨(dn_le _ _).trans (mul_le_mul_of_nonneg_right (h3 j).1 hp.le),
      (mul_le_mul_of_nonneg_right (h3 j).2 hp.le).trans (le_up _ _)⟩
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), at0_out (x := x) (by omega)]
    simp

lemma affineBounds_getD {s : ℕ} (rows : Array (Array (ℕ × ℚ))) {b l u : Array ℚ} {j : ℕ}
    (h1 : j < rows.size) (h2 : j < b.size) :
    (affineBounds (intRows (.affine s rows b)) b l u).getD j default =
      rowBounds (intRows (.affine s rows b)).den b[j]
        (rowSums (l.map (dn gridBits)) (u.map (up gridBits))
          (Array.zipWith (fun p q : ℤ => max (-p) q) (l.map (dn gridBits)) (u.map (up gridBits)))
          ((intRows (.affine s rows b)).row j)) := by
  have e : at0 b j = b[j] := by rw [at0_eq, dite_eq_left_of_eq_true (eq_true h2)]
  rw [affineBounds, each_eq, ← e]
  simp [Array.getD_eq_getD_getElem?, h1, h2]

/-- **The bounds of an affine map on the grid**: there is one entry per output, and each output lies
between the first two numbers. -/
lemma affineBounds_mem (s : ℕ) (rows : Array (Array (ℕ × ℚ))) (b : Array ℚ) {l u : Array ℚ}
    {x : Array ℝ} (hx : BoxA l u x) :
    let r := affineBounds (intRows (.affine s rows b)) b l u
    let y := Array.zipWith (fun row (bi : ℚ) => (bi : ℝ) + sdotR row x) rows b
    r.size = y.size ∧ ∀ j < y.size, ((ofGrid (r.getD j default).1 : ℚ) : ℝ) ≤ at0 y j ∧
      at0 y j ≤ ((ofGrid (r.getD j default).2.1 : ℚ) : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := intRows_row s rows b x
  refine ⟨by simp [affineBounds, each_eq], fun j hj => ?_⟩
  have hj' : j < rows.size ∧ j < b.size := by simpa using hj
  have hD : (0 : ℤ) < (intRows (.affine s rows b)).den := by exact_mod_cast h2
  have hD' : (0 : ℝ) < ((intRows (.affine s rows b)).den : ℤ) := by exact_mod_cast hD
  rw [affineBounds_getD rows hj'.1 hj'.2]
  obtain ⟨g1, g2, -⟩ := rowSums_spec (M := Array.zipWith (fun p q : ℤ => max (-p) q)
    (l.map (dn gridBits)) (u.map (up gridBits))) (grid_box hx)
    ((intRows (.affine s rows b)).row j)
  rw [h3 j hj'.1] at g1 g2
  rw [at0_zipWith, dite_eq_left_of_eq_true (eq_true hj'), ofGrid_cast, ofGrid_cast]
  unfold rowBounds
  dsimp only
  have hp := two_pow_pos gridBits
  rw [div_le_iff₀ hp, le_div_iff₀ hp]
  have e1 := ediv_le (a := (rowSums (l.map (dn gridBits)) (u.map (up gridBits))
    (Array.zipWith (fun p q : ℤ => max (-p) q) (l.map (dn gridBits)) (u.map (up gridBits)))
    ((intRows (.affine s rows b)).row j)).1) hD
  have e2 := le_neg_ediv (a := (rowSums (l.map (dn gridBits)) (u.map (up gridBits))
    (Array.zipWith (fun p q : ℤ => max (-p) q) (l.map (dn gridBits)) (u.map (up gridBits)))
    ((intRows (.affine s rows b)).row j)).2.1) hD
  have f1 := (div_le_div_iff_of_pos_right hD').2 g1
  have f2 := (div_le_div_iff_of_pos_right hD').2 g2
  have hc : ((intRows (.affine s rows b)).den : ℝ) * sdotR rows[j] x * 2 ^ gridBits /
      ((intRows (.affine s rows b)).den : ℤ) = sdotR rows[j] x * 2 ^ gridBits := by
    push_cast at hD' ⊢
    field_simp
  rw [hc] at f1 f2
  have b1 := dn_le gridBits b[j]
  have b2 := le_up gridBits b[j]
  push_cast at e1 e2 f1 f2 ⊢
  constructor <;> linarith

/-- The two sums of a row, side by side. -/
lemma rowPair_eq {L U M : Array ℤ} {K X : ℕ} (hs : L.size = U.size) (hL : ∀ j, |at0 L j| ≤ X)
    (hU : ∀ j, |at0 U j| ≤ X) (row : Array (ℕ × ℤ)) :
    rowPair (Array.zipWith (fun x y : ℤ => x + 2 ^ K * y) L U)
        (Array.zipWith (fun x y : ℤ => y + 2 ^ K * x) L U) row =
      (rowSums L U M row).1 + 2 ^ K * (rowSums L U M row).2.1 ∧
    |(rowSums L U M row).1| ≤ (Sweep.absRow row * X : ℕ) ∧
    |(rowSums L U M row).2.1| ≤ (Sweep.absRow row * X : ℕ) := by
  unfold rowPair rowSums
  rw [Sweep.absRow_eq, ← Array.foldl_toList, ← Array.foldl_toList]
  have hP : ∀ (f : ℤ → ℤ → ℤ), f 0 0 = 0 → ∀ j, at0 (Array.zipWith f L U) j =
      f (at0 L j) (at0 U j) := by
    intro f hf j
    rw [at0_zipWith']
    split_ifs with h
    · rfl
    · have h1 : ¬ j < L.size := fun h' => h ⟨h', by omega⟩
      rw [show at0 L j = 0 by simp [at0, Array.getD_eq_getD_getElem?, h1],
        show at0 U j = 0 by simp [at0, Array.getD_eq_getD_getElem?, show ¬ j < U.size by omega], hf]
  have key : ∀ (ps : List (ℕ × ℤ)) (s : ℤ) (t : ℤ × ℤ × ℤ) (B : ℤ), s = t.1 + 2 ^ K * t.2.1 →
      |t.1| ≤ B → |t.2.1| ≤ B →
      let r := ps.foldl (fun s p => if 0 ≤ p.2 then
        (s.1 + p.2 * at0 L p.1, s.2.1 + p.2 * at0 U p.1, s.2.2 + p.2 * at0 M p.1)
        else (s.1 + p.2 * at0 U p.1, s.2.1 + p.2 * at0 L p.1, s.2.2 - p.2 * at0 M p.1)) t
      ps.foldl (fun s p => s + p.2 * (if 0 ≤ p.2 then
          at0 (Array.zipWith (fun x y : ℤ => x + 2 ^ K * y) L U) p.1 else
          at0 (Array.zipWith (fun x y : ℤ => y + 2 ^ K * x) L U) p.1)) s = r.1 + 2 ^ K * r.2.1 ∧
        |r.1| ≤ B + ((ps.map fun p => p.2.natAbs).sum : ℕ) * X ∧
        |r.2.1| ≤ B + ((ps.map fun p => p.2.natAbs).sum : ℕ) * X := by
    intro ps
    induction ps with
    | nil => intro s t B h1 h2 h3; simpa using ⟨h1, h2, h3⟩
    | cons p ps ih =>
      intro s t B h1 h2 h3
      have b1 : |p.2 * at0 L p.1| ≤ p.2.natAbs * X := by
        rw [abs_mul, Int.natCast_natAbs]; exact mul_le_mul_of_nonneg_left (hL _) (abs_nonneg _)
      have b2 : |p.2 * at0 U p.1| ≤ p.2.natAbs * X := by
        rw [abs_mul, Int.natCast_natAbs]; exact mul_le_mul_of_nonneg_left (hU _) (abs_nonneg _)
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [hP _ (by simp), hP _ (by simp)]
      split_ifs with hp
      · obtain ⟨c1, c2, c3⟩ := ih (s + p.2 * (at0 L p.1 + 2 ^ K * at0 U p.1))
          (t.1 + p.2 * at0 L p.1, t.2.1 + p.2 * at0 U p.1, t.2.2 + p.2 * at0 M p.1)
          (B + p.2.natAbs * X) (by rw [h1]; ring) ((abs_add_le _ _).trans (add_le_add h2 b1))
          ((abs_add_le _ _).trans (add_le_add h3 b2))
        refine ⟨c1, c2.trans (le_of_eq ?_), c3.trans (le_of_eq ?_)⟩ <;> push_cast <;> ring
      · obtain ⟨c1, c2, c3⟩ := ih (s + p.2 * (at0 U p.1 + 2 ^ K * at0 L p.1))
          (t.1 + p.2 * at0 U p.1, t.2.1 + p.2 * at0 L p.1, t.2.2 - p.2 * at0 M p.1)
          (B + p.2.natAbs * X) (by rw [h1]; ring) ((abs_add_le _ _).trans (add_le_add h2 b2))
          ((abs_add_le _ _).trans (add_le_add h3 b1))
        refine ⟨c1, c2.trans (le_of_eq ?_), c3.trans (le_of_eq ?_)⟩ <;> push_cast <;> ring
  have := key row.toList 0 (0, 0, 0) 0 (by simp) (by simp) (by simp)
  simpa using this

/-- Two integers read back. -/
lemma unpair_eq {K : ℕ} (hK : 0 < K) {a b : ℤ} (ha : |a| < 2 ^ (K - 1)) :
    unpair K (a + 2 ^ K * b) = (a, b) := by
  have h1 := abs_lt.1 ha
  have h2 : (2 : ℤ) ^ K = 2 ^ (K - 1) + 2 ^ (K - 1) := by
    rw [← two_mul, ← pow_succ']; congr 1; omega
  have h3 : (a + 2 ^ K * b + 2 ^ (K - 1)) % 2 ^ K = a + 2 ^ (K - 1) := by
    rw [show a + 2 ^ K * b + 2 ^ (K - 1) = a + 2 ^ (K - 1) + 2 ^ K * b by ring,
      Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by linarith) (by linarith)
  unfold unpair
  dsimp only
  rw [h3, add_sub_cancel_right, add_sub_cancel_left,
    Int.mul_ediv_cancel_left _ (by positivity)]

lemma foldl_size (l : List ℤ) : ∀ m : ℕ, m ≤ l.foldl (fun m x => max m x.natAbs) m ∧
    ∀ x ∈ l, x.natAbs ≤ l.foldl (fun m x => max m x.natAbs) m :=
  Sweep.le_foldl_max Int.natAbs l

lemma at0_natAbs_le {x : Array ℤ} {X : ℕ} (h : ∀ a ∈ x.toList, a.natAbs ≤ X) (j : ℕ) :
    |at0 x j| ≤ X := by
  rw [← Int.natCast_natAbs, at0_eq]
  split_ifs with hj
  · exact_mod_cast h _ (Array.getElem_mem_toList hj)
  · simp

/-- **The box of an affine map is that of `affineBounds`.** -/
lemma affineBox_eq (op : GOp) (b : Array ℚ) {l u : Array ℚ} (hs : l.size = u.size) :
    affineBox (intRows op) b l u =
      ((affineBounds (intRows op) b l u).map fun q => ofGrid q.1,
        (affineBounds (intRows op) b l u).map fun q => ofGrid q.2.1) := by
  unfold affineBox affineBounds
  simp only [each_eq]
  set L := l.map (dn gridBits)
  set U := u.map (up gridBits)
  generalize hX : U.foldl (fun (m : ℕ) (x : ℤ) => max m x.natAbs)
    (L.foldl (fun (m : ℕ) (x : ℤ) => max m x.natAbs) 0) = X
  rw [← Array.foldl_toList, ← Array.foldl_toList] at hX
  have h1 := foldl_size L.toList 0
  have h2 := foldl_size U.toList (L.toList.foldl (fun m x => max m x.natAbs) 0)
  have hL : ∀ j, |at0 L j| ≤ X := at0_natAbs_le fun a ha => hX ▸ (h1.2 a ha).trans h2.1
  have hU : ∀ j, |at0 U j| ≤ X := at0_natAbs_le fun a ha => hX ▸ h2.2 a ha
  have hrow : ∀ (row : Array (ℕ × ℤ)) (bi : ℚ), Sweep.absRow row ≤ (intRows op).abs →
      (let s := unpair (Nat.log2 ((intRows op).abs * X) + 2)
        (rowPair (Array.zipWith (fun x y : ℤ => x + 2 ^ (Nat.log2 ((intRows op).abs * X) + 2) * y)
          L U) (Array.zipWith (fun x y : ℤ => y + 2 ^ (Nat.log2 ((intRows op).abs * X) + 2) * x)
            L U) row)
       ((rowBounds (intRows op).den bi (s.1, s.2, 0)).1,
         (rowBounds (intRows op).den bi (s.1, s.2, 0)).2.1)) =
        ((rowBounds (intRows op).den bi (rowSums L U (Array.zipWith (fun p q : ℤ => max (-p) q)
          L U) row)).1, (rowBounds (intRows op).den bi (rowSums L U
            (Array.zipWith (fun p q : ℤ => max (-p) q) L U) row)).2.1) := by
    intro row bi hr
    obtain ⟨e1, e2, -⟩ := rowPair_eq (M := Array.zipWith (fun p q : ℤ => max (-p) q) L U)
      (K := Nat.log2 ((intRows op).abs * X) + 2) (by simpa [L, U] using hs) hL hU row
    rw [e1, unpair_eq (by omega)]
    · rfl
    · refine e2.trans_lt ?_
      have h3 : Sweep.absRow row * X ≤ (intRows op).abs * X := Nat.mul_le_mul_right _ hr
      have h4 := Nat.lt_log2_self (n := (intRows op).abs * X)
      rw [show Nat.log2 ((intRows op).abs * X) + 2 - 1 = Nat.log2 ((intRows op).abs * X) + 1 by
        omega]
      exact_mod_cast h3.trans_lt h4
  refine Prod.ext ?_ ?_
  · refine Array.ext (by simp) fun i h3 h4 => ?_
    simp only [Array.getElem_map, Array.getElem_range]
    have := congrArg Prod.fst (hrow ((intRows op).row i) (at0 b i) (absRow_le op i))
    dsimp only at this
    rw [this]
  · refine Array.ext (by simp) fun i h3 h4 => ?_
    simp only [Array.getElem_map, Array.getElem_range]
    have := congrArg Prod.snd (hrow ((intRows op).row i) (at0 b i) (absRow_le op i))
    dsimp only at this
    rw [this]

/-- **The exact operations**: the output lies in the box. -/
lemma exactA_mem {bs : Boxes} {vals : Array (Array ℝ)} (op : GOp)
    (h : ∀ s ∈ reads op, BoxA (nodeB bs s).1 (nodeB bs s).2 (node vals s))
    {r : (Array ℚ × Array ℚ) × Array ℤ} (hr : exactA.step (intRows op) bs op = some r) :
    BoxA r.1.1 r.1.2 (op.evalR vals) ∧ r.2 = #[] := by
  simp only [exactA] at hr
  split_ifs at hr with hok
  cases op with
  | affine s rows b =>
    obtain rfl := (Option.some.inj hr).symm
    have hx := h s (by simp [reads])
    obtain ⟨h1, h2⟩ := affineBounds_mem s rows b hx
    rw [affineBox_eq _ b (hx.1.trans hx.2.1.symm)]
    refine ⟨⟨by simpa [GOp.evalR] using h1, by simpa [GOp.evalR] using h1, fun j => ?_⟩, rfl⟩
    simp only [GOp.evalR]
    rw [at0_map', at0_map']
    split_ifs with hj
    · have := h2 j (by rw [← h1]; exact hj)
      simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj] using this
    · rw [at0_out (x := Array.zipWith _ rows b) (by rw [← h1]; omega)]; simp
  | _ => obtain rfl := (Option.some.inj hr).symm; exact ⟨GOp.box_mem _ h hok, rfl⟩

/-! ### An affine map back -/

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
  rw [hmap, affineRows_spec T.row _ 0 _ (by simpa using hm), hzero, zero_add]
  push_cast
  rw [affineConst_eq b n As 0 (by omega)]
  -- the value of the outputs
  have hA : rowV A (Array.zipWith (fun row (bi : ℚ) => (bi : ℝ) + sdotR row x) rows b) =
      ∑ t ∈ range As.length, (As.getD t 0 : ℝ) *
        (((at0 b t : ℚ) : ℝ) + (T.den : ℝ)⁻¹ * sdotI (T.row t).toList x) := by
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

/-! ### Products and softmax back -/

/-- **A product of two nodes back**, whatever the slopes. -/
lemma mulBack_le {l u m v : Array ℚ} {x y : Array ℝ} (hx : BoxA l u x) (hy : BoxA m v y)
    (hs : x.size = y.size) :
    ∀ (As : List ℚ) (j : ℕ) (ps : List (ℕ × ℚ)) (c : ℚ) (acc acc' : Array ℚ),
      x.size ≤ acc.size → y.size ≤ acc'.size →
      ((mulBack l u m v j As ps c acc acc').1 : ℝ) +
        rowV (mulBack l u m v j As ps c acc acc').2.1 x +
        rowV (mulBack l u m v j As ps c acc acc').2.2 y ≤
          c + rowV acc x + rowV acc' y + rowL j As (Array.zipWith (· * ·) x y)
  | [], j, ps, c, acc, acc', _, _ => by simp [mulBack, rowL]
  | A :: As, j, ps, c, acc, acc', h, h' => by
    rw [mulBack, rowL]
    dsimp only
    have hj : at0 (Array.zipWith (· * ·) x y) j = at0 x j * at0 y j := by
      rw [at0_zipWith']
      split_ifs with hj
      · rfl
      · rw [at0_out (x := x) (by omega)]; ring
    rw [hj]
    split_ifs with hA
    · refine (mulBack_le hx hy hs As _ _ _ _ _ h h').trans ?_
      rw [hA]; simp
    · generalize roundSlope (pickOr (A * ProductLine.middle (at0 m j) (at0 v j)) (2 * j) ps).1 = d
      generalize roundSlope _ = e
      refine (mulBack_le hx hy hs As _ _ _ _ _ (by rwa [bump_size])
        (by rwa [bump_size])).trans ?_
      rw [rowV_bump h, rowV_bump h']
      have := ProductLine.mulConst_le (A := A) (d := d) (e := e) (hx.2.2 j).1 (hx.2.2 j).2
        (hy.2.2 j).1 (hy.2.2 j).2
      push_cast
      linarith

/-- **A square back**, whatever the slopes. -/
lemma squareBack_le {l u : Array ℚ} {x : Array ℝ} (hx : BoxA l u x) :
    ∀ (As : List ℚ) (j : ℕ) (ps : List (ℕ × ℚ)) (c : ℚ) (acc : Array ℚ), x.size ≤ acc.size →
      ((squareBack l u j As ps c acc).1 : ℝ) + rowV (squareBack l u j As ps c acc).2 x ≤
        c + rowV acc x + rowL j As (x.map fun t => t * t)
  | [], j, ps, c, acc, _ => by simp [squareBack, rowL]
  | A :: As, j, ps, c, acc, h => by
    rw [squareBack, rowL]
    dsimp only
    have hj : at0 (x.map fun t => t * t) j = at0 x j * at0 x j := by
      rw [at0_map]
      split_ifs with hj
      · rfl
      · rw [at0_out (x := x) (by omega)]; ring
    rw [hj]
    split_ifs with hA
    · refine (squareBack_le hx As _ _ _ _ h).trans ?_
      rw [hA]; simp
    · generalize roundSlope _ = d
      refine (squareBack_le hx As _ _ _ _ (by rwa [bump_size])).trans ?_
      rw [rowV_bump h]
      have := ProductLine.squareConst_le (A := A) (d := d) (hx.2.2 j).1 (hx.2.2 j).2
      push_cast
      linarith

/-- What a softmax of rows of `n` entries gives: entry `i` of `v` times
`Σ_j e^(x_j − x_i)` over the row of `i` is 1. -/
def SoftHolds (n : ℕ) (x v : Array ℝ) : Prop :=
  ∀ i < x.size, 0 < n →
    at0 v i * ∑ j ∈ range n, Real.exp (at0 x (i / n * n + j) - at0 x i) = 1

lemma softHolds_rows (n : ℕ) (x : Array ℝ) :
    SoftHolds n x (ofRows n x.size fun k => softR (rowAt n x k)) := by
  intro i hi hn
  have hm := Nat.mod_lt i hn
  have hin : i / n * n + i % n = i := by rw [mul_comm]; exact Nat.div_add_mod i n
  rw [at0_ofRows, ite_eq_left hi]
  simp only [softR, at0_rangeMap]
  have hsz : (rowAt n x (i / n)).size = n := by simp [rowAt]
  rw [hsz, ite_eq_left hm]
  have e1 : ∀ j < n, at0 (rowAt n x (i / n)) j = at0 x (i / n * n + j) := fun j hj => by
    simp only [rowAt, at0_rangeMap, ite_eq_left hj]
  rw [e1 _ hm, hin, sum_congr rfl fun j hj => by rw [e1 j (mem_range.1 hj)]]
  have hS : 0 < ∑ j ∈ range n, Real.exp (at0 x (i / n * n + j)) :=
    sum_pos (fun j _ => Real.exp_pos _) ⟨0, mem_range.2 hn⟩
  have e2 : ∑ j ∈ range n, Real.exp (at0 x (i / n * n + j) - at0 x i) =
      (∑ j ∈ range n, Real.exp (at0 x (i / n * n + j))) / Real.exp (at0 x i) := by
    rw [sum_div]; exact sum_congr rfl fun j _ => Real.exp_sub _ _
  rw [e2]
  have := (Real.exp_pos (at0 x i)).ne'
  field_simp

lemma softHolds_one (x : Array ℝ) : SoftHolds x.size x (softR x) := by
  intro i hi hn
  have h := softHolds_rows x.size x i hi hn
  rw [at0_ofRows, ite_eq_left hi, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi] at h
  have : rowAt x.size x 0 = x := by
    refine Array.ext (by simp [rowAt]) fun k h1 h2 => ?_
    simp [rowAt, at0_eq, h2]
  rw [this] at h
  rw [Nat.div_eq_of_lt hi]
  exact h

/-- **A softmax back**, whatever the factors. -/
lemma softBack_le {n : ℕ} {E : Array ℤ} {l u lx ux : Array ℚ} {x v s : Array ℝ}
    (hx : BoxA lx ux x) (hv : BoxA l u v) (hsz : v.size = x.size) (hs : SoftHolds n x s)
    (hE : ∀ j, |at0 v j - at0 s j| ≤ (ofGrid (at0 E j) : ℚ)) (hn : 0 < n) :
    ∀ (As : List ℚ) (j : ℕ) (ps : List (ℕ × ℚ)) (c : ℚ) (acc : Array ℚ), x.size ≤ acc.size →
      ((softBack (softRows n lx ux) n E l u j As ps c acc).1 : ℝ) +
        rowV (softBack (softRows n lx ux) n E l u j As ps c acc).2 x ≤
          c + rowV acc x + rowL j As v
  | [], j, ps, c, acc, _ => by simp [softBack, rowL]
  | A :: As, j, ps, c, acc, h => by
    rw [softBack, rowL]
    dsimp only
    split_ifs with hA hB
    · refine (softBack_le hx hv hsz hs hE hn As _ _ _ _ h).trans ?_
      rw [hA]; simp
    · refine (softBack_le hx hv hsz hs hE hn As _ _ _ _ h).trans ?_
      have := lowAt_le hv j A
      push_cast; linarith
    · push Not at hB
      obtain ⟨-, hj⟩ := hB
      generalize roundSlope (A * (pickOr 0 j ps).1) = B
      have hjx : j < x.size := by rw [← hsz, ← hv.1]; exact hj
      have hjn : j / n * n + j % n = j := by rw [mul_comm]; exact Nat.div_add_mod j n
      -- the row of entry `j`
      have hlt : j / n < (lx.size + n - 1) / n := by
        rw [hx.1, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hn, Nat.add_mul, one_mul]
        have := Nat.div_mul_le_self j n
        omega
      have hrow : (softRows n lx ux).getD (j / n) #[] = (Array.range n).map fun t =>
          SoftmaxLine.entry (at0 lx (j / n * n + t)) (at0 ux (j / n * n + t)) := by
        simp [softRows, Array.getD_eq_getD_getElem?, hlt]
      rw [hrow]
      have hP := SoftmaxLine.plane_le (row := (Array.range n).map fun t =>
          SoftmaxLine.entry (at0 lx (j / n * n + t)) (at0 ux (j / n * n + t)))
        (v := x) (r := j / n * n) (i := j % n) (by simpa using Nat.mod_lt j hn)
        (fun t ht => by
          have ht' : t < n := by simpa using ht
          simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, ht',
            ite_true, Option.map_some, Option.getD_some]
          exact SoftmaxLine.entry_holds (hx.2.2 _).1 (hx.2.2 _).2)
        (s := at0 s j) (by
          rw [hjn]; simpa using hs j hjx hn) (B := B) (L := at0 l j - ofGrid (at0 E j))
        (H := at0 u j + ofGrid (at0 E j))
        (by push_cast; linarith [(abs_le.1 (hE j)).2, (hv.2.2 j).1])
        (by push_cast; linarith [(abs_le.1 (hE j)).1, (hv.2.2 j).2])
      generalize SoftmaxLine.plane _ _ _ B _ _ = r at hP ⊢
      obtain ⟨b1, b2⟩ := foldl_bump (x := x) r.2 acc h
      refine (softBack_le hx hv hsz hs hE hn As _ _ _ _ (by rwa [b1])).trans ?_
      rw [b2]
      -- what the error takes from the part of the plane
      have h4 : (B : ℝ) * at0 s j - |(B : ℝ)| * (ofGrid (at0 E j) : ℚ) ≤ B * at0 v j := by
        have h5 := mul_le_mul_of_nonneg_left (hE j) (abs_nonneg (B : ℝ))
        rw [← abs_mul] at h5
        have h6 := neg_abs_le ((B : ℝ) * (at0 v j - at0 s j))
        nlinarith
      have h3 := lowAt_le hv j (A - B)
      rw [_root_.Englib.Float.qabs_eq]
      push_cast at h3 ⊢
      linarith

/-- The lines of a sigmoid or a tanh hold for its entries, `x` those of its input and `v` those of
its output. -/
def LinesHold (ls : Array (Option Lines)) (x v : Array ℝ) : Prop :=
  ∀ j r, ls.getD j none = some r → r.Holds (at0 x j) (at0 v j)

/-- **A sigmoid or a tanh back**, with lines and boxes, whatever the factors. -/
lemma smoothBack_le {ls : Array (Option Lines)} {l u : Array ℚ} {x v : Array ℝ}
    (hl : LinesHold ls x v) (hv : BoxA l u v) :
    ∀ (As : List ℚ) (j : ℕ) (ps : List (ℕ × ℚ)) (c : ℚ) (acc : Array ℚ), x.size ≤ acc.size →
      ((smoothBack ls l u j As ps c acc).1 : ℝ) + rowV (smoothBack ls l u j As ps c acc).2 x ≤
        c + rowV acc x + rowL j As v
  | [], j, ps, c, acc, _ => by simp [smoothBack, rowL]
  | A :: As, j, ps, c, acc, h => by
    rw [smoothBack, rowL]
    dsimp only
    by_cases hA : A = 0
    · rw [ite_eq_left hA]
      refine (smoothBack_le hl hv As _ _ _ _ h).trans ?_
      rw [hA]; simp
    rw [ite_eq_right hA]
    cases hr : ls.getD j none with
    | none =>
      refine (smoothBack_le hl hv As _ _ _ _ h).trans ?_
      have := lowAt_le hv j A
      push_cast; linarith
    | some r =>
      dsimp only
      generalize roundSlope (A * (pickFactor j ps).1) = B
      obtain ⟨h1, h2⟩ := hl j r hr
      have h3 := lowAt_le hv j (A - B)
      push_cast at h3
      split_ifs with hB
      · refine (smoothBack_le hl hv As _ _ _ _ (by rwa [bump_size])).trans ?_
        rw [rowV_bump h]
        have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ B by exact_mod_cast hB)
        push_cast; linarith
      · refine (smoothBack_le hl hv As _ _ _ _ (by rwa [bump_size])).trans ?_
        rw [rowV_bump h]
        have := mul_le_mul_of_nonpos_left h2
          (show (B : ℝ) ≤ 0 by exact_mod_cast (not_le.1 hB).le)
        push_cast; linarith

lemma lineSrc_reads {op : GOp} {s : ℕ} (h : lineSrc op = some s) : s ∈ reads op := by
  cases op <;> simp only [lineSrc, reduceCtorEq, Option.some.injEq] at h <;> simp [reads, h]

lemma soft_or {a b : Bool} (h : ¬ (!a && b) = true) : a = true ∨ b = false := by
  cases a <;> cases b <;> simp_all

/-- **One operation back gives a lower bound.** -/
theorem opBack_le {st : State} {vals : Array (Array ℝ)} (hB : Inv st.bs vals)
    (sl : Array (List (ℕ × ℚ))) (i : ℕ) (op : GOp) {v : Array ℝ}
    (hv : isSmooth op = false → v = op.evalR vals)
    (hv' : isSmooth op = true → v = node vals (i + 1))
    (hl : ∀ s, lineSrc op = some s →
      LinesHold (st.ls.getD i #[]) (node vals s) (node vals (i + 1)))
    (hsoft : isSoft op = true → (st.soft = true ∨ (st.er.getD i #[]).isEmpty = false) →
      (node vals (i + 1)).size = (op.evalR vals).size ∧ ∀ j,
        |at0 (node vals (i + 1)) j - at0 (op.evalR vals) j| ≤
          (ofGrid (at0 (st.er.getD i #[]) j) : ℚ))
    (hok : op.fits st.bs = true) (A : Array ℚ) (c : ℚ) {T : Table}
    {tab : Array IRows} (ht : tab.getD i default = intRows op)
    (hr : ∀ s ∈ reads op, s < T.size) :
    ((opBack tab st sl i op A c T).1 : ℝ) + tabV (opBack tab st sl i op A c T).2 vals ≤
      c + tabV T vals + rowV A v := by
  have hz : ∀ s, (node vals s).size ≤ (zerosOf st.bs s).size := fun s => by
    simp [zerosOf, (hB s).1]
  have hz0 : ∀ s, rowV (zerosOf st.bs s) (node vals s) = 0 := fun s => rowV_zeros _ _
  have smooth : ((c + boxLow (nodeB st.bs (i + 1)).1 (nodeB st.bs (i + 1)).2 0 A.toList : ℚ) : ℝ) +
      tabV T vals ≤ c + tabV T vals + rowV A (node vals (i + 1)) := by
    have := boxLow_le (hB (i + 1)) A.toList 0
    rw [rowL_toList] at this
    push_cast; linarith
  have curve : ∀ s, lineSrc op = some s → isSmooth op = true →
      (opBack tab st sl i op A c T =
        let r := smoothBack (st.ls.getD i #[]) (nodeB st.bs (i + 1)).1 (nodeB st.bs (i + 1)).2 0
          A.toList (sl.getD i []) c (zerosOf st.bs s)
        (r.1, addTo T s r.2)) →
      ((opBack tab st sl i op A c T).1 : ℝ) + tabV (opBack tab st sl i op A c T).2 vals ≤
        c + tabV T vals + rowV A v := by
    intro s h1 h2 h3
    have h := smoothBack_le (hl s h1) (hB (i + 1)) A.toList 0 (sl.getD i []) c (zerosOf st.bs s)
      (hz s)
    rw [rowL_toList, hz0] at h
    rw [h3]
    dsimp only
    rw [tabV_addTo (hr s (lineSrc_reads h1)), hv' h2]
    linarith
  have soft : ∀ s n, 0 < n → s < T.size → (node vals (i + 1)).size = (node vals s).size →
      SoftHolds n (node vals s) (op.evalR vals) →
      (∀ j, |at0 (node vals (i + 1)) j - at0 (op.evalR vals) j| ≤
        (ofGrid (at0 (st.er.getD i #[]) j) : ℚ)) →
      let r := softBack (softRows n (nodeB st.bs s).1 (nodeB st.bs s).2) n (st.er.getD i #[])
        (nodeB st.bs (i + 1)).1 (nodeB st.bs (i + 1)).2 0 A.toList (sl.getD i []) c
        (zerosOf st.bs s)
      (r.1 : ℝ) + tabV (addTo T s r.2) vals ≤ c + tabV T vals + rowV A (node vals (i + 1)) := by
    intro s n hn hsT hsz hs hE
    dsimp only
    have h := softBack_le (hB s) (hB (i + 1)) hsz hs hE hn A.toList 0 (sl.getD i []) c
      (zerosOf st.bs s) (hz s)
    rw [rowL_toList, hz0] at h
    rw [tabV_addTo hsT]
    linarith
  cases op with
  | affine s rows b =>
    have h := affineBack_eq s rows b A c (x := node vals s) (m := (nodeB st.bs s).1.size)
      (hB s).1.ge
    simp only [opBack]
    rw [ht]
    rw [tabV_addTo (hr s (by simp [reads])), hv rfl, GOp.evalR]
    linarith
  | relu s =>
    have h := leakyBack_le 0 (hB s) A.toList 0 (sl.getD i []) c (zerosOf st.bs s) (hz s)
    rw [rowL_toList, hz0] at h
    have e : (node vals s).map (max 0) = (node vals s).map (leakyRR 0) := by
      congr 1; funext t; unfold leakyRR
      split_ifs with ht
      · exact max_eq_right ht
      · simp [max_eq_left (not_le.1 ht).le]
    simp only [opBack]
    rw [tabV_addTo (hr s (by simp [reads])), hv rfl, GOp.evalR, e]
    linarith
  | leaky s a =>
    have h := leakyBack_le a (hB s) A.toList 0 (sl.getD i []) c (zerosOf st.bs s) (hz s)
    rw [rowL_toList, hz0] at h
    simp only [opBack]
    rw [tabV_addTo (hr s (by simp [reads])), hv rfl, GOp.evalR]
    linarith
  | add p q =>
    simp only [opBack]
    rw [tabV_addTo (by rw [addTo_size]; exact hr q (by simp [reads])),
      tabV_addTo (hr p (by simp [reads])), hv rfl, GOp.evalR]
    have hs : (node vals p).size = (node vals q).size := by
      rw [← (hB p).1, ← (hB q).1]; simpa [GOp.fits] using hok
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
    have h := maxBack_le (hB s) groups A.toList 0 (sl.getD i []) c (zerosOf st.bs s) (hz s)
    rw [rowL_toList, hz0] at h
    simp only [opBack]
    rw [tabV_addTo (hr s (by simp [reads])), hv rfl, GOp.evalR]
    linarith
  | sigmoid s => exact curve s rfl rfl rfl
  | tanh s => exact curve s rfl rfl rfl
  | exp s => exact curve s rfl rfl rfl
  | recip s => exact curve s rfl rfl rfl
  | sin s => exact curve s rfl rfl rfl
  | cos s => exact curve s rfl rfl rfl
  | mul p q =>
    have hs : (node vals p).size = (node vals q).size := by
      rw [← (hB p).1, ← (hB q).1]; simpa [GOp.fits] using hok
    have h := mulBack_le (hB p) (hB q) hs A.toList 0 (sl.getD i []) c (zerosOf st.bs p)
      (zerosOf st.bs q) (hz p) (hz q)
    rw [rowL_toList, hz0, hz0] at h
    simp only [opBack]
    rw [tabV_addTo (by rw [addTo_size]; exact hr q (by simp [reads])),
      tabV_addTo (hr p (by simp [reads])), hv rfl, GOp.evalR]
    linarith
  | square s =>
    have h := squareBack_le (hB s) A.toList 0 (sl.getD i []) c (zerosOf st.bs s) (hz s)
    rw [rowL_toList, hz0] at h
    simp only [opBack]
    rw [tabV_addTo (hr s (by simp [reads])), hv rfl, GOp.evalR]
    linarith
  | softmax s =>
    rw [hv' rfl]
    simp only [opBack]
    split_ifs with hc
    · exact smooth
    · simp only [Bool.or_eq_true, not_or, beq_iff_eq] at hc
      obtain ⟨he1, he2⟩ := hsoft rfl (soft_or hc.1.2)
      refine soft s _ (Nat.pos_of_ne_zero hc.2) (hr s (by simp [reads])) ?_ ?_ he2
      · rw [he1]; simp [GOp.evalR, softR]
      · simp only [softLen, (hB s).1]
        exact softHolds_one _
  | softrows s n =>
    rw [hv' rfl]
    simp only [opBack]
    split_ifs with hc
    · exact smooth
    · simp only [Bool.or_eq_true, not_or, beq_iff_eq] at hc
      obtain ⟨he1, he2⟩ := hsoft rfl (soft_or hc.1.2)
      refine soft s n (Nat.pos_of_ne_zero hc.2) (hr s (by simp [reads])) ?_ ?_ he2
      · rw [he1]; simp [GOp.evalR, ofRows_size]
      · exact softHolds_rows n _

/-- Going back one operation keeps the size of the table, and touches only the nodes it reads. -/
lemma opBack_table (tab : Array IRows) (st : State) (sl : Array (List (ℕ × ℚ))) (i : ℕ)
    (op : GOp) (A : Array ℚ)
    (c : ℚ) (T : Table) : (opBack tab st sl i op A c T).2.size = T.size ∧
      ∀ k, (∀ s ∈ reads op, k ≠ s) → (opBack tab st sl i op A c T).2.getD k #[] = T.getD k #[] := by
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
  | sigmoid s => exact ⟨addTo_size _ _ _, fun k hk => one _ _ _ _ (hk s (by simp [reads]))⟩
  | tanh s => exact ⟨addTo_size _ _ _, fun k hk => one _ _ _ _ (hk s (by simp [reads]))⟩
  | square s => exact ⟨addTo_size _ _ _, fun k hk => one _ _ _ _ (hk s (by simp [reads]))⟩
  | exp s => exact ⟨addTo_size _ _ _, fun k hk => one _ _ _ _ (hk s (by simp [reads]))⟩
  | recip s => exact ⟨addTo_size _ _ _, fun k hk => one _ _ _ _ (hk s (by simp [reads]))⟩
  | sin s => exact ⟨addTo_size _ _ _, fun k hk => one _ _ _ _ (hk s (by simp [reads]))⟩
  | cos s => exact ⟨addTo_size _ _ _, fun k hk => one _ _ _ _ (hk s (by simp [reads]))⟩
  | mul a b =>
    refine ⟨by simp only [opBack, addTo_size], fun k hk => ?_⟩
    simp only [opBack]
    rw [one _ _ _ _ (hk b (by simp [reads])), one _ _ _ _ (hk a (by simp [reads]))]
  | softmax s =>
    simp only [opBack]
    split_ifs
    · exact ⟨rfl, fun _ _ => rfl⟩
    · exact ⟨addTo_size _ _ _, fun k hk => one _ _ _ _ (hk s (by simp [reads]))⟩
  | softrows s _ =>
    simp only [opBack]
    split_ifs
    · exact ⟨rfl, fun _ _ => rfl⟩
    · exact ⟨addTo_size _ _ _, fun k hk => one _ _ _ _ (hk s (by simp [reads]))⟩

/-! ### A run of the network -/

/-- Whether `E` bounds the errors of an operation: one that is not smooth, or a softmax for which
bounds are given. -/
def HasErr (op : GOp) (E : Array ℤ) : Prop :=
  isSmooth op = false ∨ (isSoft op = true ∧ E.isEmpty = false)

/-- **What the values of the nodes must be**, for the arithmetic `ar`: each operation reads nodes
before its own and gives the next one; where the values that it reads are in the boxes, its output
is in the box that `ar` gives and, where the errors are bounded (`HasErr`), within them of the exact
output. -/
structure Run (ar : Arith) (ops : Array GOp) (vals : Array (Array ℝ)) : Prop where
  /-- Each operation reads nodes before its own. -/
  before : ∀ i < ops.size, ∀ s ∈ reads (ops.getD i default), s ≤ i
  /-- The output is in its box, and near the exact one. -/
  step : ∀ i < ops.size, ∀ bs : Boxes,
    (∀ s ∈ reads (ops.getD i default), BoxA (nodeB bs s).1 (nodeB bs s).2 (node vals s)) →
    ∀ r, ar.step (intRows (ops.getD i default)) bs (ops.getD i default) = some r →
      BoxA r.1.1 r.1.2 (node vals (i + 1)) ∧ (HasErr (ops.getD i default) r.2 → ∀ j,
        |at0 (node vals (i + 1)) j - at0 ((ops.getD i default).evalR vals) j| ≤
          (ofGrid (at0 r.2 j) : ℚ))
  /-- An entry of the output of a function of one variable is between its lines. -/
  line : ∀ i < ops.size, ∀ s, lineSrc (ops.getD i default) = some s →
    ∀ j < (node vals s).size, ∀ l u : ℚ, (l : ℝ) ≤ at0 (node vals s) j → at0 (node vals s) j ≤ u →
      ∀ r, ar.line (ops.getD i default) l u = some r →
        r.Holds (at0 (node vals s) j) (at0 (node vals (i + 1)) j)
  /-- A softmax is exact, if `ar` says so. -/
  soft : ar.soft = true → ∀ i < ops.size, isSoft (ops.getD i default) = true →
    node vals (i + 1) = (ops.getD i default).evalR vals
  /-- A softmax has as many outputs as the exact one. -/
  size : ∀ i < ops.size, isSoft (ops.getD i default) = true →
    (node vals (i + 1)).size = ((ops.getD i default).evalR vals).size

/-- The errors of the operations are bounded by `er`, where it bounds them. -/
def ErrInv (ops : Array GOp) (er : Errs) (vals : Array (Array ℝ)) : Prop :=
  ∀ i < ops.size, HasErr (ops.getD i default) (er.getD i #[]) → ∀ j,
    |at0 (node vals (i + 1)) j - at0 ((ops.getD i default).evalR vals) j| ≤
      (ofGrid (at0 (er.getD i #[]) j) : ℚ)

/-- The conditions of the operations on the sizes of the boxes. -/
def OkAll (ops : Array GOp) (bs : Boxes) : Prop :=
  ∀ i < ops.size, (ops.getD i default).fits bs = true

/-- Each softmax gives its exact value, if `soft` says so. -/
def SoftInv (ops : Array GOp) (soft : Bool) (vals : Array (Array ℝ)) : Prop :=
  soft = true → ∀ i < ops.size, isSoft (ops.getD i default) = true →
    node vals (i + 1) = (ops.getD i default).evalR vals

/-- The lines hold. -/
def LineInv (ops : Array GOp) (ls : Array (Array (Option Lines))) (vals : Array (Array ℝ)) : Prop :=
  ∀ i < ops.size, ∀ s, lineSrc (ops.getD i default) = some s →
    LinesHold (ls.getD i #[]) (node vals s) (node vals (i + 1))

/-- **What a state says of a run**: the values are in the boxes, the errors are bounded, the lines
hold, and the operations meet their conditions. -/
structure Good (ops : Array GOp) (st : State) (vals : Array (Array ℝ)) : Prop where
  /-- The values of the nodes are in their boxes. -/
  box : Inv st.bs vals
  /-- The errors are bounded. -/
  err : ErrInv ops st.er vals
  /-- The lines hold. -/
  line : LineInv ops st.ls vals
  /-- The operations meet their conditions. -/
  ok : OkAll ops st.bs
  /-- What the state says of each softmax. -/
  soft : SoftInv ops st.soft vals

lemma errSum_le {E : Array ℤ} {x y : Array ℝ}
    (h : ∀ j, |at0 x j - at0 y j| ≤ (ofGrid (at0 E j) : ℚ)) :
    ∀ (As : List ℚ) (j : ℕ),
      rowL j As y ≤ rowL j As x + (errSum E j As : ℝ) / 2 ^ (Farkas.slopeBits + gridBits)
  | [], _ => by simp [rowL, errSum]
  | A :: As, j => by
    have ih := errSum_le h As (j + 1)
    have hj := h j
    rw [ofGrid_cast] at hj
    have hE : (0 : ℝ) ≤ ((at0 E j : ℤ) : ℝ) / 2 ^ gridBits := (abs_nonneg _).trans hj
    have h1 : (A : ℝ) * at0 y j ≤
        A * at0 x j + |(A : ℝ)| * (((at0 E j : ℤ) : ℝ) / 2 ^ gridBits) := by
      have h2 := mul_le_mul_of_nonneg_left hj (abs_nonneg (A : ℝ))
      rw [← abs_mul] at h2
      have h3 := neg_abs_le ((A : ℝ) * (at0 x j - at0 y j))
      nlinarith
    simp only [rowL, errSum]
    by_cases hA : A.num = 0
    · rw [Rat.num_eq_zero] at hA
      subst hA; simpa using ih
    · have hu := le_up Farkas.slopeBits (_root_.Englib.Float.qabs A)
      rw [_root_.Englib.Float.qabs_eq] at hu
      push_cast at hu
      have hu' : |(A : ℝ)| ≤ up Farkas.slopeBits |A| / 2 ^ Farkas.slopeBits := by
        rw [le_div_iff₀ (two_pow_pos _)]; exact hu
      have h4 := mul_le_mul_of_nonneg_right hu' hE
      rw [ite_eq_right hA, _root_.Englib.Float.qabs_eq]
      have h5 : ((up Farkas.slopeBits |A| * at0 E j + errSum E (j + 1) As : ℤ) : ℝ) /
          2 ^ (Farkas.slopeBits + gridBits) =
          up Farkas.slopeBits |A| / 2 ^ Farkas.slopeBits * (((at0 E j : ℤ) : ℝ) / 2 ^ gridBits) +
            (errSum E (j + 1) As : ℝ) / 2 ^ (Farkas.slopeBits + gridBits) := by
        push_cast; rw [pow_add]; field_simp
      rw [h5]
      linarith

/-- Without bounds on the errors, there are none. -/
lemma eq_of_no_error {E : Array ℤ} (hE : E.isEmpty = true) {x y : ℝ} {j : ℕ}
    (h : |x - y| ≤ (ofGrid (at0 E j) : ℚ)) : x = y := by
  rw [Array.isEmpty_iff.1 hE, ofGrid_cast] at h
  simp only [at0, Array.getD_eq_getD_getElem?] at h
  simpa [sub_eq_zero] using h

/-- **What the errors may take from a linear form.** -/
lemma errCost_le {E : Array ℤ} {x y : Array ℝ}
    (h : ∀ j, |at0 x j - at0 y j| ≤ (ofGrid (at0 E j) : ℚ)) (A : Array ℚ) :
    rowV A y ≤ rowV A x + (errCost E A : ℚ) := by
  have h1 := errSum_le h A.toList 0
  rw [rowL_toList, rowL_toList] at h1
  unfold errCost
  split_ifs with hE
  · simp [rowV, fun j => eq_of_no_error hE (h j)]
  · push_cast; exact h1

/-- **Going back through the operations gives a lower bound**, whatever the slopes. -/
theorem goBack_le {ar : Arith} {ops : Array GOp} {vals : Array (Array ℝ)} (hR : Run ar ops vals)
    {st : State} (hS : Good ops st vals)
    (sl : Array (List (ℕ × ℚ))) :
    ∀ (n : ℕ), n ≤ ops.size → ∀ (c : ℚ) (T : Table), n < T.size →
      (∀ k, n < k → T.getD k #[] = #[]) →
        (goBack ops (tabOf ops) st sl n c T : ℝ) ≤ c + tabV T vals
  | 0, _, c, T, hT, hk => by
    have h := boxLow_le (hS.box 0) (T.getD 0 #[]).toList 0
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
    by_cases hAe : A.isEmpty = true
    · rw [ite_eq_left hAe]
      refine goBack_le hR hS sl n (by omega) c T (by omega) fun k hk' => ?_
      rcases Nat.lt_or_ge (n + 1) k with h | h
      · exact hk k h
      · obtain rfl : k = n + 1 := by omega
        rw [hA]; exact Array.isEmpty_iff.1 hAe
    · rw [ite_eq_right hAe]
      have hs : (T.setIfInBounds (n + 1) #[]).size = T.size := by simp
      have hclear := getD_clear T (n + 1)
      generalize T.setIfInBounds (n + 1) #[] = T' at hc hs hclear ⊢
      have hb := hR.before n (by omega)
      have hnear := hS.err n (by omega)
      have hok := hS.ok n (by omega)
      have hlin := hS.line n (by omega)
      have hsft : isSoft (ops.getD n default) = true →
          (st.soft = true ∨ (st.er.getD n #[]).isEmpty = false) →
          (node vals (n + 1)).size = ((ops.getD n default).evalR vals).size ∧ ∀ j,
            |at0 (node vals (n + 1)) j - at0 ((ops.getD n default).evalR vals) j| ≤
              (ofGrid (at0 (st.er.getD n #[]) j) : ℚ) := by
        intro h1 h2
        refine ⟨hR.size n (by omega) h1, ?_⟩
        cases hE : (st.er.getD n #[]).isEmpty with
        | false => exact hS.err n (by omega) (Or.inr ⟨h1, hE⟩)
        | true =>
          intro j
          rw [hS.soft (h2.resolve_right (by rw [hE]; decide)) n (by omega) h1,
            Array.isEmpty_iff.1 hE]
          simp [ofGrid, at0]
      have htab : (tabOf ops).getD n default = intRows (ops.getD n default) := by
        simp [tabOf, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem
          (show n < ops.size by omega)]
      generalize ops.getD n default = op at hb hnear hok hlin hsft htab ⊢
      obtain ⟨t1, t2⟩ := opBack_table (tabOf ops) st sl n op A
        (if isSmooth op then c else c - errCost (st.er.getD n #[]) A) T'
      refine (goBack_le hR hS sl n (by omega) _ _ (by rw [t1, hs]; omega)
        fun k hk' => ?_).trans ?_
      · rw [t2 k fun s hs' => by have := hb s hs'; omega, hclear]
        split_ifs with h
        · rfl
        · exact hk k (by omega)
      · have hr : ∀ s ∈ reads op, s < T'.size := fun s hs' => by have := hb s hs'; omega
        cases hsm : isSmooth op with
        | true =>
          have h := opBack_le hS.box sl n op (v := node vals (n + 1)) (by simp [hsm]) (fun _ => rfl)
            hlin hsft hok A c (T := T') htab hr
          simp only [ite_true]
          linarith
        | false =>
          have h := opBack_le hS.box sl n op (v := op.evalR vals) (fun _ => rfl) (by simp [hsm])
            hlin hsft hok A (c - errCost (st.er.getD n #[]) A) (T := T') htab hr
          have h2 := errCost_le (hnear (Or.inl hsm)) A
          simp only [Bool.false_eq_true, ite_false]
          push_cast at h
          linarith

lemma getD_replicate (n k : ℕ) : (Array.replicate n (#[] : Array ℚ)).getD k #[] = #[] := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split_ifs <;> rfl

/-- **A lower bound of a form in one node and the input.** -/
theorem nodeLow_le {ar : Arith} {ops : Array GOp} {vals : Array (Array ℝ)} (hR : Run ar ops vals)
    {st : State} (hS : Good ops st vals)
    (sl : Array (List (ℕ × ℚ))) {i : ℕ}
    (hi : i ≤ ops.size) (c : ℚ) (C e : Array ℚ) :
    (nodeLow ops (tabOf ops) st sl i c C e : ℝ) ≤
      c + rowV C (node vals i) + rowV e (node vals 0) := by
  unfold nodeLow
  refine (goBack_le hR hS sl i hi c _ (by simp [addTo_size]) fun k hk => ?_).trans ?_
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
lemma entryRange_mem {ar : Arith} {ops : Array GOp} {vals : Array (Array ℝ)} (hR : Run ar ops vals)
    {st : State} (hS : Good ops st vals) (sl : Array (List (ℕ × ℚ)))
    {i : ℕ} (hi : i ≤ ops.size) (j : ℕ) :
    ((entryRange ops (tabOf ops) st sl i j).1 : ℝ) ≤ at0 (node vals i) j ∧
      at0 (node vals i) j ≤ (entryRange ops (tabOf ops) st sl i j).2 := by
  have h1 := nodeLow_le hR hS sl hi 0 (unitArr j 1) #[]
  have h2 := nodeLow_le hR hS sl hi 0 (unitArr j (-1)) #[]
  rw [rowV_unit, rowV_empty] at h1 h2
  push_cast at h1 h2
  constructor
  · refine le_trans ?_
      (show ((nodeLow ops (tabOf ops) st sl i 0 (unitArr j 1) #[] : ℚ) : ℝ) ≤ _ by linarith)
    exact_mod_cast _root_.Englib.Float.downQ_le _
  · refine le_trans
      (show _ ≤ ((-nodeLow ops (tabOf ops) st sl i 0 (unitArr j (-1)) #[] : ℚ) : ℝ) by
      push_cast; linarith) ?_
    exact_mod_cast _root_.Englib.Float.le_upQ _

/-- The conditions of the operations depend on the sizes of the boxes only. -/
lemma okAll_of_size {ops : Array GOp} {bs bs' : Boxes} (h : OkAll ops bs)
    (hs : ∀ k, (nodeB bs' k).1.size = (nodeB bs k).1.size) : OkAll ops bs' := by
  intro i hi
  have := h i hi
  revert this
  cases ops.getD i default <;> simp only [GOp.fits, hs] <;> exact id

/-- Cutting entries of a node by true ranges, one after the other. -/
lemma foldl_narrow_inv {vals : Array (Array ℝ)} (i : ℕ) : ∀ (qs : List (ℕ × ℚ × ℚ)),
    (∀ q ∈ qs, (q.2.1 : ℝ) ≤ at0 (node vals i) q.1 ∧ at0 (node vals i) q.1 ≤ q.2.2) →
      ∀ {bs : Boxes}, Inv bs vals →
        Inv (qs.foldl (fun bs q => narrow bs i q.1 q.2) bs) vals ∧
          ∀ k, (nodeB (qs.foldl (fun bs q => narrow bs i q.1 q.2) bs) k).1.size =
            (nodeB bs k).1.size
  | [], _, _, hB => ⟨hB, fun _ => rfl⟩
  | q :: qs, hq, _, hB => by
    obtain ⟨h1, h2⟩ := foldl_narrow_inv i qs (fun q' h => hq q' (by simp [h]))
      (narrow_inv hB (hq q (by simp)))
    exact ⟨h1, fun k => (h2 k).trans (narrow_size _ _ _ _ _)⟩

lemma narrowNode_inv {ar : Arith} {ops : Array GOp} {vals : Array (Array ℝ)} (hR : Run ar ops vals)
    {st : State} (hS : Good ops st vals) (sl : Array (List (ℕ × ℚ)))
    {i : ℕ} (hi : i ≤ ops.size) (js : List ℕ) :
    Inv (narrowNode ops (tabOf ops) st sl i js) vals ∧
      ∀ k, (nodeB (narrowNode ops (tabOf ops) st sl i js) k).1.size = (nodeB st.bs k).1.size := by
  unfold narrowNode
  rw [Par.map_eq]
  refine foldl_narrow_inv i _ (fun q hq => ?_) hS.box
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 hq
  exact entryRange_mem hR hS sl hi j

/-- Cutting the box of a node by one that holds its values keeps the values in their boxes. -/
lemma cut_inv {bs : Boxes} {vals : Array (Array ℝ)} (hB : Inv bs vals) {i : ℕ}
    {b : Array ℚ × Array ℚ} (hm : BoxA b.1 b.2 (node vals i)) :
    let bs' := bs.modify i fun lu => (Array.zipWith max lu.1 b.1, Array.zipWith min lu.2 b.2)
    Inv bs' vals ∧ ∀ k, (nodeB bs' k).1.size = (nodeB bs k).1.size := by
  have h0 := hB i
  refine ⟨fun k => ?_, fun k => ?_⟩
  · rw [nodeB_modify _ _ _ _ (by simp)]
    split_ifs with hk
    · subst hk
      refine ⟨by simp [h0.1, hm.1], by simp [h0.2.1, hm.2.1], fun j => ?_⟩
      rw [at0_zipWith', at0_zipWith', h0.1, h0.2.1, hm.1, hm.2.1]
      split_ifs with hj
      · push_cast
        exact ⟨max_le (h0.2.2 j).1 (hm.2.2 j).1, le_min (h0.2.2 j).2 (hm.2.2 j).2⟩
      · rw [at0_out (x := node vals k) (by omega)]; simp
    · exact hB k
  · rw [nodeB_modify _ _ _ _ (by simp)]
    split_ifs with hk
    · subst hk; simp [h0.1, hm.1]
    · rfl

lemma nodeB_push (bs : Boxes) (b : Array ℚ × Array ℚ) (k : ℕ) :
    nodeB (bs.push b) k = if k = bs.size then b else nodeB bs k := by
  simp only [nodeB, Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split_ifs <;> rfl

lemma tabOf_getD {ops : Array GOp} {i : ℕ} (hi : i < ops.size) :
    (tabOf ops).getD i default = intRows (ops.getD i default) := by
  simp [tabOf, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]

lemma linesOf_hold {ar : Arith} {ops : Array GOp} {vals : Array (Array ℝ)} (hR : Run ar ops vals)
    {bs : Boxes} {i : ℕ} (hi : i < ops.size) {s : ℕ} (hs : lineSrc (ops.getD i default) = some s)
    (hB : BoxA (nodeB bs s).1 (nodeB bs s).2 (node vals s)) :
    LinesHold (linesOf ar bs (ops.getD i default)) (node vals s) (node vals (i + 1)) := by
  have hL := hR.line i hi s hs
  generalize ops.getD i default = op at hs hL ⊢
  intro j r hr
  simp only [linesOf, hs] at hr
  by_cases hj : j < (nodeB bs s).1.size
  · refine hL j (hB.1 ▸ hj) _ _ (hB.2.2 j).1 (hB.2.2 j).2 r ?_
    simpa [Array.getD_eq_getD_getElem?, hj] using hr
  · simp [Array.getD_eq_getD_getElem?, hj] at hr

lemma again_inv {ar : Arith} {ops : Array GOp} {vals : Array (Array ℝ)} (hR : Run ar ops vals)
    {st : State} (hS : Good ops st vals) {i : ℕ} (hi : i < ops.size) :
    Good ops (again ar ops (tabOf ops) st i) vals := by
  unfold again
  dsimp only
  rw [tabOf_getD hi]
  cases hr : ar.step (intRows (ops.getD i default)) st.bs (ops.getD i default) with
  | none => exact hS
  | some r =>
    obtain ⟨h1, h2⟩ := hR.step i hi st.bs (fun s _ => hS.box s) r hr
    obtain ⟨c1, c2⟩ := cut_inv hS.box h1
    refine ⟨c1, fun k hk hs j => ?_, fun k hk s hs => ?_, okAll_of_size hS.ok c2,
      hS.soft⟩
    · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds] at hs
      by_cases h : i = k
      · subst h
        by_cases hlt : i < st.er.size
        · simp only [hlt, ite_true, Option.getD_some] at hs ⊢
          simpa [Array.getD_eq_getD_getElem?] using
            h2 (by simpa [Array.getD_eq_getD_getElem?] using hs) j
        · have := hS.err i hk (by
            simpa [hlt, Array.getD_eq_getD_getElem?] using hs) j
          simp only [Array.getD_eq_getD_getElem?] at this
          simpa [hlt] using this
      · have := hS.err k hk (by simpa [h, Array.getD_eq_getD_getElem?] using hs) j
        simp only [Array.getD_eq_getD_getElem?] at this
        simpa [h] using this
    · have old := hS.line k hk s hs
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds] at old ⊢
      by_cases h : i = k
      · subst h
        by_cases hlt : i < st.ls.size
        · have := linesOf_hold hR hi hs (hS.box s)
          simp only [Array.getD_eq_getD_getElem?] at this
          simpa [hlt] using this
        · simpa [hlt] using old
      · simpa [h] using old

/-- **Going forward**: the state says something true of the run. -/
theorem forward_inv {ar : Arith} {ops : Array GOp} {vals : Array (Array ℝ)}
    (hR : Run ar ops vals) {l u : Array ℚ} (hx : BoxA l u (node vals 0)) :
    ∀ n ≤ ops.size, ∀ st, forward ar ops (tabOf ops) l u n = some st →
      (st.bs.size = n + 1 ∧ st.er.size = n ∧ st.ls.size = n ∧ st.soft = ar.soft) ∧
        (∀ k ≤ n, BoxA (nodeB st.bs k).1 (nodeB st.bs k).2 (node vals k)) ∧
        ∀ i < n, (HasErr (ops.getD i default) (st.er.getD i #[]) → ∀ j,
          |at0 (node vals (i + 1)) j - at0 ((ops.getD i default).evalR vals) j| ≤
            (ofGrid (at0 (st.er.getD i #[]) j) : ℚ)) ∧
          ∀ s, lineSrc (ops.getD i default) = some s →
            LinesHold (st.ls.getD i #[]) (node vals s) (node vals (i + 1))
  | 0, _, st, h => by
    obtain rfl := (Option.some.inj h).symm
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun k hk => ?_, fun i hi => absurd hi (by omega)⟩
    obtain rfl : k = 0 := by omega
    exact hx
  | n + 1, hn, st, h => by
    simp only [forward, tabOf_getD (show n < ops.size by omega)] at h
    cases hs : forward ar ops (tabOf ops) l u n with
    | none => simp only [hs, reduceCtorEq] at h
    | some st0 =>
      obtain ⟨⟨h1, h2, h2', h2s⟩, h3, h4⟩ := forward_inv hR hx n (by omega) st0 hs
      cases hr : ar.step (intRows (ops.getD n default)) st0.bs (ops.getD n default) with
      | none => simp only [hs, hr, reduceCtorEq] at h
      | some r =>
        simp only [hs, hr] at h
        obtain rfl := (Option.some.inj h).symm
        have hbox : ∀ s ∈ reads (ops.getD n default),
            BoxA (nodeB st0.bs s).1 (nodeB st0.bs s).2 (node vals s) :=
          fun s hs' => h3 s (hR.before n (by omega) s hs')
        obtain ⟨g1, g2⟩ := hR.step n (by omega) st0.bs hbox r hr
        refine ⟨⟨by simp [h1], by simp [h2], by simp [h2'], h2s⟩, fun k hk => ?_, fun i hi =>
          ⟨fun hsm j => ?_, fun s hs' => ?_⟩⟩
        · rw [nodeB_push, h1]
          split_ifs with hk'
          · subst hk'; exact g1
          · exact h3 k (by omega)
        · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, h2] at hsm ⊢
          by_cases hin : i = n
          · subst hin
            simpa [Array.getD_eq_getD_getElem?] using
              g2 (by simpa [Array.getD_eq_getD_getElem?] using hsm) j
          · have := (h4 i (by omega)).1 (by
              simpa [hin, Array.getD_eq_getD_getElem?] using hsm) j
            simp only [Array.getD_eq_getD_getElem?] at this
            simpa [hin] using this
        · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, h2']
          by_cases hin : i = n
          · subst hin
            have := linesOf_hold hR (by omega) hs' (hbox s (lineSrc_reads hs'))
            simp only [Array.getD_eq_getD_getElem?] at this
            simpa using this
          · have := (h4 i (by omega)).2 s hs'
            simp only [Array.getD_eq_getD_getElem?] at this
            simpa [hin] using this

/-- **The boxes found by going back hold the values of the nodes**, and the errors stay bounded. -/
theorem ranges_inv {ar : Arith} {ops : Array GOp} {vals : Array (Array ℝ)} (hR : Run ar ops vals)
    (sl : Array (List (ℕ × ℚ))) {st : State} (hS : Good ops st vals) :
    Good ops (ranges ar ops (tabOf ops) sl st) vals := by
  unfold ranges
  have hl : ∀ i ∈ List.range ops.size, i < ops.size := fun i h => List.mem_range.1 h
  generalize List.range ops.size = is at hl
  induction is generalizing st with
  | nil => exact hS
  | cons i is ih =>
    simp only [List.foldl_cons]
    have a := again_inv hR hS (hl i (by simp))
    have hn := narrowNode_inv hR a sl (i := i + 1) (hl i (by simp))
      (wanted ops (again ar ops (tabOf ops) st i).bs (i + 1))
    have hl' : ∀ k ∈ is, k < ops.size := fun k h => hl k (by simp [h])
    split
    · exact ih ⟨hn.1, a.err, a.line, okAll_of_size a.ok hn.2, a.soft⟩ hl'
    · exact ih ⟨hn.1, a.err, a.line, okAll_of_size a.ok hn.2, a.soft⟩ hl'
    · exact ih ⟨hn.1, a.err, a.line, okAll_of_size a.ok hn.2, a.soft⟩ hl'
    · exact ih a hl'

/-- **A case split keeps what is known**, for a true fact on the entry. -/
lemma cutAt_inv {ar : Arith} {ops : Array GOp} {vals : Array (Array ℝ)} (hR : Run ar ops vals)
    {st : State} (hS : Good ops st vals) {i j : ℕ} {p : ℚ × ℚ}
    (hp : (p.1 : ℝ) ≤ at0 (node vals i) j ∧ at0 (node vals i) j ≤ p.2) :
    Good ops (cutAt ar ops i j p st) vals := by
  have hB := narrow_inv hS.box hp
  refine ⟨hB, hS.err, fun k hk s hs => ?_, okAll_of_size hS.ok (narrow_size _ _ _ _),
    hS.soft⟩
  have old := hS.line k hk s hs
  have hL := hR.line k hk s hs
  simp only [cutAt, relines, Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx] at old hs hL ⊢
  generalize ops[k]?.getD default = op at hs hL ⊢
  cases hr : st.ls[k]? with
  | none => intro j' r h; simp at h
  | some ls0 =>
    rw [hr] at old
    simp only [Option.map_some, Option.getD_some] at old ⊢
    split_ifs with hc
    · obtain ⟨hc1, hc2⟩ := hc
      rw [hs] at hc1
      obtain rfl := Option.some.inj hc1
      intro j' r h
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds] at h
      by_cases hjj : j = j'
      · subst hjj
        by_cases hlt : j < ls0.size
        · exact hL j ((hB s).1 ▸ hc2) _ _ ((hB s).2.2 j).1 ((hB s).2.2 j).2 r
            (by simpa [hlt] using h)
        · exact old j r (by simp [hlt] at h)
      · exact old j' r (by
          simp only [Array.getD_eq_getD_getElem?]; simpa [hjj] using h)
    · exact old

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

/-- In a well-formed graph, each operation gives the next node of the run. -/
theorem step_gRun {ops : Array GOp} (h : wellFormed ops = true) (x : Array ℝ) :
    ∀ i < ops.size, node (gRun ops.toList x) (i + 1) =
      (ops.getD i default).evalR (gRun ops.toList x) := by
  simp only [wellFormed, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  intro i hi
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

/-- **The run of a well-formed graph.** -/
theorem run_gRun {ops : Array GOp} (h : wellFormed ops = true) (x : Array ℝ) :
    Run exactA ops (gRun ops.toList x) := by
  have hstep := step_gRun h x
  simp only [wellFormed, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  refine ⟨h, fun i hi bs hB r hr => ?_, fun i hi s hs j hj l u h1 h2 r hr => ?_,
    fun _ i hi _ => hstep i hi, fun i hi _ => by rw [hstep i hi]⟩
  · obtain ⟨h1, h2⟩ := exactA_mem _ hB hr
    rw [hstep i hi]
    refine ⟨h1, fun _ j => ?_⟩
    rw [h2, sub_self, abs_zero, ofGrid_cast]
    simp [at0]
  · rw [hstep i hi]
    generalize ops.getD i default = op at hs hr ⊢
    cases op <;> simp only [lineSrc, reduceCtorEq, Option.some.injEq] at hs <;> subst hs <;>
      simp only [GOp.evalR] <;> rw [at0_map, ite_eq_left hj]
    · obtain rfl := Option.some.inj hr; exact sigLines_mem h1 h2
    · obtain rfl := Option.some.inj hr; exact tanhLines_mem h1 h2
    · obtain rfl := Option.some.inj hr; exact expLines_mem h1 h2
    · exact recipLines_mem hr h1 h2
    · obtain rfl := Option.some.inj hr; exact sinLines_mem h1 h2
    · obtain rfl := Option.some.inj hr; exact cosLines_mem h1 h2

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
lemma oblOk_claim {ar : Arith} {vals : Array (Array ℝ)} (hR : Run ar Q.ops vals) {st : State}
    (hS : Good Q.ops st vals)
    {k : ℕ} {L : Leaf} (h : oblOk Q (tabOf Q.ops) ⟨st, some k, L⟩ = true) :
    dotR (Q.claims.getD k ([], 0)).1 (node vals Q.ops.size) ≤ (Q.claims.getD k ([], 0)).2 := by
  simp only [oblOk, decide_eq_true_eq] at h
  have h1 := nodeLow_le hR hS L.slopes le_rfl (Q.claims.getD k ([], 0)).2
    ((Q.claims.getD k ([], 0)).1.map (- ·)).toArray #[]
  rw [rowV_empty, rowV_toArray, dotR, dotR_neg] at h1
  have h2 : (0 : ℝ) ≤ (claimLow Q (tabOf Q.ops) st L (Q.claims.getD k ([], 0)).1
    (Q.claims.getD k ([], 0)).2 : ℚ) := by exact_mod_cast h
  unfold claimLow at h2
  unfold dotR
  linarith

/-- The weighted sum of `d − a · x − c · y` over claims, in the form that `anyLow` bounds. -/
lemma combo_eq (qs : List (ℚ × AnyClaim)) (x y : Array ℝ) :
    ((Farkas.combo (qs.map fun q => (q.1, q.2.c, q.2.d))).2 : ℝ) -
        dotR (Farkas.combo (qs.map fun q => (q.1, q.2.c, q.2.d))).1 y -
        dotR (Farkas.combo (qs.map fun q => (q.1, q.2.a, 0))).1 x =
      (qs.map fun q => (q.1 : ℝ) * (q.2.d - dotR q.2.c y - dotR q.2.a x)).sum := by
  rw [(combo_rowL _ _).1, (combo_rowL _ _).1, (combo_rowL y _).2]
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    linarith

/-- **When every claim of a list is broken**, no weights at least 0 make the sum of
`d − a · x − c · y` above 0, nor 0 with a weight above 0 on a claim that is not strict. -/
lemma all_broken {ws : List ℚ} {cs : List AnyClaim} {x y : Array ℝ} (hw : ∀ w ∈ ws, 0 ≤ w)
    (hV : ∀ v ∈ cs, ¬ Holds v x y) {low : ℝ}
    (hlow : low ≤ ((ws.zip cs).map fun q => (q.1 : ℝ) * (q.2.d - dotR q.2.c y - dotR q.2.a x)).sum)
    (hr : 0 < low ∨ 0 ≤ low ∧ ∃ q ∈ ws.zip cs, 0 < q.1 ∧ q.2.strict = false) : False := by
  let val : ℚ × AnyClaim → ℝ := fun q => (q.1 : ℝ) * (q.2.d - dotR q.2.c y - dotR q.2.a x)
  change low ≤ ((ws.zip cs).map val).sum at hlow
  have hb : ∀ q ∈ ws.zip cs, val q ≤ 0 ∧ (0 < q.1 → q.2.strict = false → val q < 0) := by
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
  have hall : ∀ y ∈ (ws.zip cs).map val, y ≤ 0 := by
    intro y hy
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
    exact (hb q hq).1
  rcases hr with hr | ⟨hr, q, hq, hq1, hq2⟩
  · linarith [sumR_nonpos hall]
  · linarith [sumR_neg hall ⟨val q, List.mem_map.2 ⟨q, hq, rfl⟩, (hb q hq).2 hq1 hq2⟩]

lemma oblOk_any {ar : Arith} {vals : Array (Array ℝ)} (hR : Run ar Q.ops vals) {st : State}
    (hS : Good Q.ops st vals)
    {L : Leaf} (h : oblOk Q (tabOf Q.ops) ⟨st, none, L⟩ = true)
    (hV : ∀ v ∈ Q.any, ¬ Holds v (node vals 0) (node vals Q.ops.size)) : False := by
  simp only [oblOk, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨hw, hr⟩ := h
  refine all_broken hw hV (low := (anyLow Q (tabOf Q.ops) st L : ℚ)) ?_ ?_
  · rw [← combo_eq]
    have h1 := nodeLow_le hR hS L.slopes le_rfl
      (Farkas.combo ((L.weights.zip Q.any).map fun q => (q.1, q.2.c, q.2.d))).2
      ((Farkas.combo ((L.weights.zip Q.any).map fun q => (q.1, q.2.c, q.2.d))).1.map
        (- ·)).toArray
      ((Farkas.combo ((L.weights.zip Q.any).map fun q => (q.1, q.2.a, 0))).1.map (- ·)).toArray
    rw [rowV_toArray, rowV_toArray, dotR, dotR, dotR_neg, dotR_neg] at h1
    refine h1.trans (le_of_eq ?_)
    simp only [dotR]; ring
  · refine hr.imp (fun h => by exact_mod_cast h) fun h => ⟨by exact_mod_cast h.1, ?_⟩
    obtain ⟨q, hq, hq1, hq2⟩ := h.2
    exact ⟨q, hq, hq1, by simpa using hq2⟩

lemma obls_sound {ar : Arith} {vals : Array (Array ℝ)} (hR : Run ar Q.ops vals)
    (hV : ∀ v ∈ Q.any, ¬ Holds v (node vals 0) (node vals Q.ops.size)) :
    ∀ (t : Tree) (st : State), Good Q.ops st vals →
      (∀ o ∈ obls ar Q (tabOf Q.ops) st t, oblOk Q (tabOf Q.ops) o = true) →
        Q.any = [] ∧ ∀ k < Q.claims.length,
          dotR (Q.claims.getD k ([], 0)).1 (node vals Q.ops.size) ≤ (Q.claims.getD k ([], 0)).2
  | .leaf ls, st, hS, h => by
    rw [obls] at h
    split_ifs at h with ha
    · refine ⟨List.isEmpty_iff.1 ha, fun k hk => ?_⟩
      exact oblOk_claim hR hS (h _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩))
    · exact (oblOk_any hR hS (h _ (List.mem_singleton.2 rfl)) hV).elim
  | .split i j v t0 t1, st, hS, h => by
    rw [obls] at h
    have hx := (hS.box i).2.2 j
    rcases le_total (at0 (node vals i) j) (v : ℝ) with hv | hv
    · exact obls_sound hR hV t0 _ (cutAt_inv hR hS ⟨hx.1, hv⟩)
        fun o ho => h o (List.mem_append_left _ ho)
    · exact obls_sound hR hV t1 _ (cutAt_inv hR hS ⟨hv, hx.2⟩)
        fun o ho => h o (List.mem_append_right _ ho)
  | .ranges t sl, st, hS, h => by
    rw [obls] at h
    exact obls_sound hR hV t _ (ranges_inv hR sl hS) h

/-- The parts of a tree ask for the same checks as the whole. -/
lemma mem_obls_parts {ar : Arith} {tab : Array IRows} : ∀ (t : Tree) (st : State),
    ∀ o ∈ obls ar Q tab st t, ∃ p ∈ parts ar Q st t, o ∈ obls ar Q tab p.1 p.2
  | .split i j v t0 t1, st, o, h => by
    rw [obls] at h
    rw [parts]
    rcases List.mem_append.1 h with h | h
    · obtain ⟨p, hp, ho⟩ := mem_obls_parts t0 _ o h
      exact ⟨p, List.mem_append_left _ hp, ho⟩
    · obtain ⟨p, hp, ho⟩ := mem_obls_parts t1 _ o h
      exact ⟨p, List.mem_append_right _ hp, ho⟩
  | .leaf ls, st, o, h => ⟨(st, .leaf ls), by simp [parts], h⟩
  | .ranges t sl, st, o, h => ⟨(st, .ranges t sl), by simp [parts], h⟩

/-- **What going forward gives is true of a run** from an input of the box, when every operation
meets its conditions. -/
theorem forward_good {ar : Arith} {ops : Array GOp} {l u : Array ℚ} {vals : Array (Array ℝ)}
    (hR : Run ar ops vals) (hs : vals.size ≤ ops.size + 1) (hx : BoxA l u (node vals 0)) {s : State}
    (hf : forward ar ops (tabOf ops) l u ops.size = some s)
    (hok : ops.all (·.fits s.bs) = true) : Good ops s vals := by
  obtain ⟨⟨h1, h2, -, hsft⟩, h3, h4⟩ := forward_inv hR hx _ le_rfl s hf
  rw [Array.all_eq_true] at hok
  refine ⟨fun k => ?_, fun i hi => (h4 i hi).1, fun i hi => (h4 i hi).2, fun i hi => ?_,
    fun h => hR.soft (hsft ▸ h)⟩
  · rcases Nat.lt_or_ge ops.size k with hk | hk
    · have e1 : nodeB s.bs k = (#[], #[]) := by
        have : s.bs[k]? = none := Array.getElem?_eq_none (by omega)
        simp [nodeB, Array.getD_eq_getD_getElem?, this]
      have e2 : node vals k = #[] := by
        have : vals[k]? = none := Array.getElem?_eq_none (by omega)
        simp [node, Array.getD_eq_getD_getElem?, this]
      rw [e1, e2]; exact boxA_empty
    · exact h3 k hk
  · simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi] using hok i hi

/-- **What a passing check says of a run**, exact or not, from an input of the box, if its input and
its output break every claim of `any`. -/
theorem checkWith_sound {ar : Arith} {t : Tree} (h : checkWith ar Q t = true)
    {vals : Array (Array ℝ)} (hR : Run ar Q.ops vals) (hs : vals.size ≤ Q.ops.size + 1)
    (hx : BoxA Q.lo Q.hi (node vals 0))
    (hV : ∀ v ∈ Q.any, ¬ Holds v (node vals 0) (node vals Q.ops.size)) :
    Q.any = [] ∧ ∀ k < Q.claims.length,
      dotR (Q.claims.getD k ([], 0)).1 (node vals Q.ops.size) ≤ (Q.claims.getD k ([], 0)).2 := by
  unfold checkWith at h
  dsimp only at h
  cases hf : forward ar Q.ops (tabOf Q.ops) Q.lo Q.hi Q.ops.size with
  | none => simp [hf] at h
  | some s =>
    simp only [hf, Bool.and_eq_true, Par.all_eq, Par.map_eq, List.all_map, List.all_eq_true,
      Function.comp_apply, id_eq] at h
    refine obls_sound hR hV t s (forward_good hR hs hx hf h.1.2) fun o ho => ?_
    obtain ⟨p, hp, ho'⟩ := mem_obls_parts t s o ho
    exact h.2 p hp o ho'

/-- A passing check says that the graph is well formed. -/
lemma wellFormed_of_check {ar : Arith} {t : Tree} (h : checkWith ar Q t = true) :
    wellFormed Q.ops = true := by
  unfold checkWith at h
  dsimp only at h
  cases hf : forward ar Q.ops (tabOf Q.ops) Q.lo Q.hi Q.ops.size with
  | none => simp [hf] at h
  | some s =>
    simp only [hf, Bool.and_eq_true] at h
    exact h.1.1

/-- What a passing check says of a real input of the box that breaks every claim of `any`. -/
lemma check_sound {t : Tree} (h : check Q t = true) {x : Array ℝ} (hx : BoxA Q.lo Q.hi x)
    (hV : ∀ v ∈ Q.any, ¬ Holds v x (gEval Q.ops.toList x)) :
    Q.any = [] ∧ ∀ k < Q.claims.length,
      dotR (Q.claims.getD k ([], 0)).1 (gEval Q.ops.toList x) ≤ (Q.claims.getD k ([], 0)).2 := by
  have hf := foldl_node Q.ops.toList #[x]
  have h0 : node (gRun Q.ops.toList x) 0 = x := (hf.2 0 (by simp)).trans (by simp [node])
  have hn : gEval Q.ops.toList x = node (gRun Q.ops.toList x) Q.ops.size := by simp [gEval]
  rw [hn] at hV ⊢
  refine checkWith_sound h (run_gRun (wellFormed_of_check h) x) ?_ (by rw [h0]; exact hx)
    (by rw [h0]; exact hV)
  have := hf.1
  simp only [gRun]
  rw [this]; simp [Nat.add_comm]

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
