/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.GraphFast.Defs
public import Englib.Core.NeuralNet.GraphProof
public import Englib.Core.NeuralNet.Sweep

/-!
# Properties of network graphs, many bounds at once

`Englib.Core.NeuralNet.GraphProof` proves linear claims on the outputs of a network graph by going
back through the operations, once for each bound, with fractions. Most of its time goes to the
ranges of the entries that matter: two bounds each. This module finds many bounds together.

**The method.** All entries of all nodes are numbered in one line. From the boxes, each entry gets
two linear forms of entries before it, one below the entry and one below its opposite (`cellsOf`):
the rows of an affine map, the lines around a ReLU or a smooth function, the planes of a product, of
a maximum or of a softmax. These do not depend on the bound that is looked for, so one backward
sweep (`Englib.Core.NeuralNet.Sweep`) serves many bounds, on integers. The leaves of a proof under
the same boxes also go back together: a slope given by the certificate, or an entry cut on the way
to a leaf, gives the entry a form of its own in the lane of that leaf (`ownStep`).

The rounding makes the bounds weaker, by about `2^(−fracBits)` of the numbers. A claim that they do
not prove is checked again by `GraphProof`, so the check accepts every proof that
`GraphProof.checkWith` accepts.

## Main definitions

* `GraphFast.planeV`: the value of a plane.
* `GraphFast.KOk`: what the checker knows is true of a run.

## Main statements

* `GraphFast.planeOf_le`: **the plane of an entry is below its multiple**, for every operation.
* `GraphFast.rangesFast_ok`: the boxes found hold the values of the nodes.
* `GraphFast.checkWith_sound`, `GraphFast.sound_all`, `GraphFast.sound_any`: **if the check passes,
  every real input of the box meets the claims**.
* `GraphFast.check_of_check`: every proof that `GraphProof.check` accepts passes.

## Tags

neural network, bound propagation, branch and bound, packed arithmetic

## Summary

- Contents: the check of properties of network graphs with many backward bounds in each sweep
- Results: **a passing check proves the property for every real input of the box**; it accepts every
  proof that the check with one bound at a time accepts
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace GraphFast

open GraphProof
open Farkas (AnyClaim)
open Sweep (Cell Step Lin absRow fracBits dotZ)
open Finset

/-! ### All entries in one line -/

/-- The entries of a list of vectors, one after the other. -/
noncomputable def lineV : List (Array ℝ) → ℕ → ℝ
  | [], _ => 0
  | v :: vs, n => if n < v.size then at0 v n else lineV vs (n - v.size)

/-- The number of the first entry of vector `i`. -/
def firstOf : List (Array ℝ) → ℕ → ℕ
  | _, 0 => 0
  | [], _ + 1 => 0
  | v :: vs, i + 1 => v.size + firstOf vs i

lemma firstOf_zero (l : List (Array ℝ)) : firstOf l 0 = 0 := by cases l <;> rfl

lemma firstOf_succ : ∀ (l : List (Array ℝ)) (i : ℕ),
    firstOf l (i + 1) = firstOf l i + (l.getD i #[]).size
  | [], i => by cases i <;> simp [firstOf]
  | v :: vs, 0 => by simp [firstOf, firstOf_zero]
  | v :: vs, i + 1 => by
    rw [firstOf, firstOf_succ vs i, firstOf, List.getD_cons_succ, Nat.add_assoc]

lemma lineV_at : ∀ (l : List (Array ℝ)) (i j : ℕ), j < (l.getD i #[]).size →
    lineV l (firstOf l i + j) = at0 (l.getD i #[]) j
  | [], i, j, h => by simp at h
  | v :: vs, 0, j, h => by
    rw [List.getD_cons_zero] at h ⊢
    rw [firstOf_zero, Nat.zero_add, lineV, ite_eq_left h]
  | v :: vs, i + 1, j, h => by
    rw [List.getD_cons_succ] at h ⊢
    rw [firstOf, lineV, ite_eq_right (by omega), show v.size + firstOf vs i + j - v.size =
      firstOf vs i + j by omega, lineV_at vs i j h]

variable {ops : Array GOp} {vals : Array (Array ℝ)}

/-- The entries of all the nodes, in one line. -/
noncomputable def Z (vals : Array (Array ℝ)) : ℕ → ℝ := lineV vals.toList

/-- The number of the first entry of node `i`. -/
def F (vals : Array (Array ℝ)) (i : ℕ) : ℕ := firstOf vals.toList i

lemma toList_getD (i : ℕ) : vals.toList.getD i #[] = node vals i := by
  simp [node, List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?]

lemma F_succ (i : ℕ) : F vals (i + 1) = F vals i + (node vals i).size := by
  rw [F, firstOf_succ, toList_getD]; rfl

lemma F_mono {i k : ℕ} (h : i ≤ k) : F vals i ≤ F vals k := by
  induction k with
  | zero => rw [Nat.le_zero.1 h]
  | succ k ih =>
    rcases Nat.lt_or_ge i (k + 1) with h1 | h1
    · exact (ih (by omega)).trans (by rw [F_succ]; omega)
    · rw [show i = k + 1 by omega]

lemma F_lt {i j k : ℕ} (hj : j < (node vals i).size) (h : i < k) : F vals i + j < F vals k := by
  have h1 := F_succ (vals := vals) i
  have h2 := F_mono (vals := vals) (show i + 1 ≤ k by omega)
  omega

lemma Z_at {i j : ℕ} (hj : j < (node vals i).size) :
    Z vals (F vals i + j) = at0 (node vals i) j := by
  have := lineV_at vals.toList i j (by rwa [toList_getD])
  rwa [toList_getD] at this

/-! ### Rounding -/

lemma lt_dn (b : ℕ) (q : ℚ) : (q : ℝ) * 2 ^ b ≤ dn b q + 1 := by
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have h := Int.lt_ediv_add_one_mul_self (q.num * 2 ^ b) (b := (q.den : ℤ))
    (by exact_mod_cast q.den_pos)
  have h' : (q.num : ℝ) * 2 ^ b < (dn b q + 1) * q.den := by unfold dn; exact_mod_cast h
  have hq : (q : ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
  rw [hq, div_mul_eq_mul_div, div_le_iff₀ hd]
  exact h'.le

lemma dn_exact {b : ℕ} {q : ℚ} (h : exactQ b q = true) : ((dn b q : ℤ) : ℝ) = q * 2 ^ b := by
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  simp only [exactQ, beq_iff_eq] at h
  have h1 := Int.ediv_mul_cancel_of_emod_eq_zero h
  have h2 : ((dn b q : ℤ) : ℝ) * q.den = q.num * 2 ^ b := by unfold dn; exact_mod_cast h1
  have hq : (q : ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
  rw [hq, div_mul_eq_mul_div, eq_div_iff hd, h2]

/-- **A coefficient rounded down**, with what that may cost. -/
lemma cost_le {b : ℕ} {q l : ℚ} {z : ℝ} (h : (l : ℝ) ≤ z) :
    ((dn b q : ℤ) : ℝ) * z + (cost b q l : ℤ) ≤ q * 2 ^ b * z := by
  unfold cost
  split_ifs with he
  · rw [dn_exact he]; simp
  · have h1 := dn_le b q
    have h2 := lt_dn b q
    have h3 : ((l.floor : ℤ) : ℝ) ≤ l := by exact_mod_cast Rat.floor_le l
    push_cast
    rcases le_total 0 z with hz | hz
    · have := mul_le_mul_of_nonneg_right h1 hz
      have := min_le_left (0 : ℝ) (l.floor : ℝ)
      linarith
    · have := min_le_right (0 : ℝ) (l.floor : ℝ)
      nlinarith

lemma below_ok {l : ℚ} {z : ℝ} (h : (l : ℝ) ≤ z) : -(2 ^ fracBits * z) ≤ (below l : ℕ) := by
  have h1 := le_up fracBits (max 0 (-l))
  have h2 : ((up fracBits (max 0 (-l)) : ℤ) : ℝ) ≤ (below l : ℕ) := by
    unfold below; exact_mod_cast Int.self_le_toNat _
  have h3 : -z ≤ ((max 0 (-l) : ℚ) : ℝ) := by
    push_cast; exact (neg_le_neg h).trans (le_max_right _ _)
  have h4 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 2 ^ fracBits by positivity)
  linarith

/-! ### Cells -/

variable {z : ℕ → ℝ} {n : ℕ}

lemma dotZ_nil (z : ℕ → ℝ) (s : ℕ) : dotZ z s [] = 0 := rfl

lemma boxCell_ok {l u : ℚ} (h : (l : ℝ) ≤ z n ∧ z n ≤ u) :
    (boxCell l u).Wf n ∧ (boxCell l u).Ok n z := by
  have h1 := dn_le fracBits l
  have h2 := dn_le fracBits (-u)
  have hp : (0 : ℝ) ≤ 2 ^ fracBits := by positivity
  have h3 := mul_le_mul_of_nonneg_right h.1 hp
  have h4 := mul_le_mul_of_nonneg_right h.2 hp
  refine ⟨⟨by simp [boxCell], by simp [boxCell], by simp [boxCell, absRow],
    by simp [boxCell, absRow]⟩, ⟨?_, ?_, below_ok h.1⟩⟩
  · simp only [boxCell, List.toList_toArray, dotZ_nil]; linarith
  · simp only [boxCell, List.toList_toArray, dotZ_nil, Bool.false_eq_true, ite_false]
    push_cast at h2; linarith

/-- The terms of a sum with the same weight. -/
lemma same_terms (js : List ℕ) (w : ℤ) (z : ℕ → ℝ) :
    dotZ z 0 (js.map fun j => (j, w)) = w * (js.map z).sum ∧
      ((js.map fun j => (j, w)).map fun p : ℕ × ℤ => p.2.natAbs).sum = js.length * w.natAbs := by
  induction js with
  | nil => simp [dotZ]
  | cons j js ih =>
    obtain ⟨h1, h2⟩ := ih
    unfold dotZ at h1 ⊢
    constructor
    · rw [List.map_cons, List.map_cons, List.sum_cons, h1, List.map_cons, List.sum_cons]
      simp only [Nat.zero_add]; ring
    · rw [List.map_cons, List.map_cons, List.sum_cons, h2, List.length_cons]; ring

lemma sumCell_ok {js : Array ℕ} {e l : ℚ} (hj : ∀ j ∈ js.toList, j < n) (hl : (l : ℝ) ≤ z n)
    (h : |z n - (js.toList.map z).sum| ≤ e) :
    (sumCell js e l).Wf n ∧ (sumCell js e l).Ok n z := by
  have h1 := dn_le fracBits (-e)
  push_cast at h1
  have hlo : (sumCell js e l).lo.toList = js.toList.map fun j => (j, (2 ^ fracBits : ℤ)) := by
    simp only [sumCell, Array.toList_map]
  have hd : dotZ z 0 (sumCell js e l).lo.toList = 2 ^ fracBits * (js.toList.map z).sum := by
    rw [hlo, (same_terms _ _ z).1]; push_cast; rfl
  have ha : absRow (sumCell js e l).lo = (sumCell js e l).abs := by
    rw [Sweep.absRow_eq, hlo, (same_terms _ _ z).2, Int.natAbs_pow]
    rfl
  obtain ⟨h2, h3⟩ := abs_le.1 h
  have hp : (0 : ℝ) < 2 ^ fracBits := by positivity
  refine ⟨⟨fun p hp => ?_, fun h => absurd h (by simp [sumCell]), ha.le,
    fun h => absurd h (by simp [sumCell])⟩, ⟨?_, ?_, below_ok hl⟩⟩
  · simp only [sumCell, Array.toList_map, List.mem_map] at hp ⊢
    obtain ⟨j, hj', rfl⟩ := hp
    simpa using hj j hj'
  · rw [show (sumCell js e l).s = 0 from rfl, hd]
    simp only [sumCell]
    nlinarith
  · rw [show (sumCell js e l).s = 0 from rfl, hd]
    simp only [sumCell, ite_true]
    nlinarith

/-! ### Planes -/

/-- **The value of a plane.** -/
noncomputable def planeV (vals : Array (Array ℝ)) (p : Plane) : ℝ :=
  (p.1.map fun t => (t.2.2 : ℝ) * at0 (node vals t.1) t.2.1).sum + p.2

/-- **What the checker knows of a run is true**: the state, and for the first `m` nodes the numbers,
the cells and the lower ends of the entries. -/
structure KOk (ops : Array GOp) (vals : Array (Array ℝ)) (m : ℕ) (k : Known) : Prop where
  /-- The state. -/
  st : Good ops k.st vals
  /-- The numbers of the first entries. -/
  off : ∀ i ≤ m, k.off.getD i 0 = F vals i
  /-- How many there are. -/
  offS : k.off.size = m + 1
  /-- A cell for each entry. -/
  size : k.cells.size = F vals m
  /-- The cells read earlier entries. -/
  wf : ∀ n < k.cells.size, (k.cells.getD n default).Wf n
  /-- The cells hold. -/
  ok : ∀ n < k.cells.size, (k.cells.getD n default).Ok n (Z vals)
  /-- A lower end for each entry. -/
  loS : k.lo.size = F vals m
  /-- The lower ends hold. -/
  lo : ∀ n < F vals m, ((at0 k.lo n : ℚ) : ℝ) ≤ Z vals n

variable {k : Known} {m i : ℕ}

lemma KOk.at_eq (h : KOk ops vals m k) {s j : ℕ} (hs : s ≤ m) : k.at s j = F vals s + j := by
  rw [Known.at, h.off s hs]

lemma KOk.sizeB (h : KOk ops vals m k) (s : ℕ) :
    (nodeB k.st.bs s).1.size = (node vals s).size := (h.st.box s).1

/-- **A plane in integers is below it.** -/
lemma intPlane_le (h : KOk ops vals m k) (hi : i < m) (b : ℕ) {p : Plane}
    (hp : readsOk k.st.bs i p = true) :
    (∀ t ∈ (intPlane b k p).1.toList, t.1 < F vals m) ∧
      dotZ (Z vals) 0 (intPlane b k p).1.toList + ((intPlane b k p).2 : ℤ) ≤
        2 ^ b * planeV vals p := by
  obtain ⟨ts, c⟩ := p
  simp only [readsOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
  have hc := dn_le b c
  have key : (∀ t ∈ ts, k.at t.1 t.2.1 < F vals m) ∧
      ((ts.map fun t => (((dn b t.2.2 : ℤ) : ℝ) * Z vals (0 + k.at t.1 t.2.1))).sum +
        (((ts.map fun t => cost b t.2.2 (at0 k.lo (k.at t.1 t.2.1))).sum : ℤ) : ℝ) ≤
          2 ^ b * (ts.map fun t => (t.2.2 : ℝ) * at0 (node vals t.1) t.2.1).sum) := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      obtain ⟨h1, h2⟩ := hp t (by simp)
      obtain ⟨i1, i2⟩ := ih fun t' ht' => hp t' (by simp [ht'])
      rw [h.sizeB] at h2
      have h3 : k.at t.1 t.2.1 < F vals m := by rw [h.at_eq (by omega)]; exact F_lt h2 (by omega)
      have h4 := cost_le (b := b) (q := t.2.2) (h.lo _ h3)
      rw [h.at_eq (by omega), Z_at h2, ← h.at_eq (s := t.1) (by omega)] at h4
      refine ⟨fun t' ht' => ?_, ?_⟩
      · rcases List.mem_cons.1 ht' with rfl | ht'
        · exact h3
        · exact i1 t' ht'
      · simp only [List.map_cons, List.sum_cons, Int.cast_add]
        rw [Nat.zero_add]
        nth_rewrite 1 [h.at_eq (show t.1 ≤ m by omega)]
        rw [Z_at h2]
        nlinarith
  refine ⟨fun t ht => ?_, ?_⟩
  · simp only [intPlane, List.mem_map] at ht
    obtain ⟨t, ht, rfl⟩ := ht
    exact key.1 t ht
  · simp only [intPlane, dotZ, List.map_map, planeV, Int.cast_add]
    have := key.2
    simp only [Function.comp_def]
    push_cast at this ⊢
    linarith

/-- **An entry between two planes.** -/
lemma planeCell_ok (h : KOk ops vals m k) (hi : i < m) {l u : ℚ} {p q : Plane}
    (hn : F vals m ≤ n) (hb : (l : ℝ) ≤ Z vals n ∧ Z vals n ≤ u) (hp : planeV vals p ≤ Z vals n)
    (hq : planeV vals q ≤ -Z vals n) :
    (planeCell k i l u p q).Wf n ∧ (planeCell k i l u p q).Ok n (Z vals) := by
  unfold planeCell
  split_ifs with hr
  · rw [Bool.and_eq_true] at hr
    obtain ⟨a1, a2⟩ := intPlane_le h hi fracBits hr.1
    obtain ⟨b1, b2⟩ := intPlane_le h hi fracBits hr.2
    have hw : (0 : ℝ) ≤ 2 ^ fracBits := by positivity
    have c1 := mul_le_mul_of_nonneg_left hp hw
    have c2 := mul_le_mul_of_nonneg_left hq hw
    refine ⟨⟨fun t ht => ?_, fun _ t ht => ?_, le_max_left _ _, fun _ => le_max_right _ _⟩,
      ⟨?_, ?_, below_ok hb.1⟩⟩
    · have := a1 t ht; dsimp only; omega
    · have := b1 t ht; dsimp only; omega
    · dsimp only; linarith
    · simp only [Bool.false_eq_true, ite_false]; linarith
  · exact boxCell_ok hb

/-! ### The planes of each operation -/

lemma planeV_nil (c : ℚ) : planeV vals ([], c) = c := by simp [planeV]

/-- What an error of at most `e` may take from a multiple of a value. -/
lemma err_mul {A e : ℚ} {y f : ℝ} (h : |y - f| ≤ e) :
    A * f - ((_root_.Englib.Float.qabs A * e : ℚ) : ℝ) ≤ A * y := by
  have h1 := mul_le_mul_of_nonneg_left h (abs_nonneg (A : ℝ))
  rw [← abs_mul] at h1
  have h2 := neg_abs_le ((A : ℝ) * (y - f))
  rw [_root_.Englib.Float.qabs_eq]
  push_cast
  linarith

lemma maxPlane_le {l u : Array ℚ} {s : ℕ} (hx : BoxA l u (node vals s)) {g : Array ℕ}
    (f e A : ℚ) :
    planeV vals (maxPlane s l u g f e A) ≤ A * gmaxR (node vals s) g - e := by
  unfold maxPlane
  dsimp only
  split_ifs with h3 h4
  · set j := argLow l g
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Array.all_eq_true',
      beq_iff_eq, Array.contains_iff_mem] at h3
    obtain ⟨hj, hA⟩ := h3
    have hle := le_gmaxR (node vals s) hj
    have : (A : ℝ) * at0 (node vals s) j ≤ A * gmaxR (node vals s) g := by
      rcases hA with hA | hA
      · exact mul_le_mul_of_nonneg_left hle (by exact_mod_cast hA)
      · have : gmaxR (node vals s) g ≤ at0 (node vals s) j := gmaxR_le hj fun i hi => by
          rcases hA i hi with rfl | h5
          · exact le_rfl
          · exact ((hx.2.2 i).2.trans (by exact_mod_cast h5)).trans (hx.2.2 j).1
        rw [le_antisymm this hle]
    simp only [planeV, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast
    linarith
  · obtain ⟨h5, h6⟩ := h4
    revert h5 h6
    generalize maxLine l u (A * f) g.toList = ds
    intro h5 h6
    have hne : g.toList ≠ [] := fun h7 => by
      rw [h7, List.reverse_nil, List.map_eq_nil_iff] at h5; exact h6 h5
    obtain ⟨j, hj, hmax⟩ := gmaxR_mem (node vals s) hne
    have hj' : j ∈ ds.map (·.1) := by rw [h5]; simpa using hj
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj'
    have := maxConst_le hx A hq
    simp only [planeV, List.map_map, Function.comp_def]
    rw [hmax]
    push_cast
    linarith
  · have b1 := gmax_le_gmaxR (fun j => (hx.2.2 j).1) g
    have b2 := gmaxR_le_gmax (fun j => (hx.2.2 j).2) g
    have : ((min (A * gmax l g) (A * gmax u g) : ℚ) : ℝ) ≤ A * gmaxR (node vals s) g := by
      push_cast
      rcases le_total 0 (A : ℝ) with hA | hA
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left b1 hA)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left b2 hA)
    rw [planeV_nil]
    push_cast at this ⊢
    linarith

lemma linePlane_le {own : Array ℚ × Array ℚ} {v : Array ℝ} (hv : BoxA own.1 own.2 v) {s j : ℕ}
    {r : Option SmoothLine.Lines}
    (hr : ∀ r', r = some r' → r'.Holds (at0 (node vals s) j) (at0 v j)) (f A : ℚ) :
    planeV vals (linePlane s own r f j A) ≤ A * at0 v j := by
  cases r with
  | none => simp only [linePlane]; rw [planeV_nil]; exact lowAt_le hv j A
  | some r =>
    obtain ⟨h1, h2⟩ := hr r rfl
    simp only [linePlane]
    generalize A * f = B
    have h3 := lowAt_le hv j (A - B)
    push_cast at h3
    split_ifs with hB
    · have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ B by exact_mod_cast hB)
      simp only [planeV, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      push_cast; linarith
    · have := mul_le_mul_of_nonpos_left h2
        (show (B : ℝ) ≤ 0 by exact_mod_cast (not_le.1 hB).le)
      simp only [planeV, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      push_cast; linarith

lemma softPlane_le {s n : ℕ} {e : ℚ} {own : Array ℚ × Array ℚ} {lx ux : Array ℚ}
    {v t : Array ℝ} (hx : BoxA lx ux (node vals s)) (hv : BoxA own.1 own.2 v) {j : ℕ} {f : ℚ}
    (hf : f ≠ 0 → j < (node vals s).size ∧ SoftHolds n (node vals s) t ∧
      |at0 v j - at0 t j| ≤ e) (A : ℚ) :
    planeV vals (softPlane s (softRows n lx ux) n e own f j A) ≤ A * at0 v j := by
  unfold softPlane
  dsimp only
  split_ifs with hB
  · rw [planeV_nil]; exact lowAt_le hv j A
  push Not at hB
  obtain ⟨hB0, hn0⟩ := hB
  obtain ⟨hjx, hs, hE⟩ := hf fun h => hB0 (by rw [h, mul_zero])
  generalize A * f = B at hB0 ⊢
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  have h3 := lowAt_le hv j (A - B)
  push_cast at h3
  have hjn : j / n * n + j % n = j := by rw [mul_comm]; exact Nat.div_add_mod j n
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
    (v := node vals s) (r := j / n * n) (i := j % n) (by simpa using Nat.mod_lt j hn)
    (fun t ht => by
      have ht' : t < n := by simpa using ht
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, ht',
        ite_true, Option.map_some, Option.getD_some]
      exact SoftmaxLine.entry_holds (hx.2.2 _).1 (hx.2.2 _).2)
    (s := at0 t j) (by rw [hjn]; simpa using hs j hjx hn) (B := B) (L := at0 own.1 j - e)
    (H := at0 own.2 j + e)
    (by push_cast; linarith [(abs_le.1 hE).2, (hv.2.2 j).1])
    (by push_cast; linarith [(abs_le.1 hE).1, (hv.2.2 j).2])
  generalize SoftmaxLine.plane _ _ _ B _ _ = r at hP ⊢
  have h4 := err_mul (A := B) hE
  simp only [planeV, List.map_map, Function.comp_def]
  push_cast at h4 ⊢
  linarith

/-- The error of an entry of an operation that is not smooth. -/
lemma err_at {st : State} (hS : Good ops st vals) (hi : i < ops.size)
    (h : isSmooth (ops.getD i default) = false) (j : ℕ) :
    |at0 (node vals (i + 1)) j - at0 ((ops.getD i default).evalR vals) j| ≤
      (ofGrid (at0 (st.er.getD i #[]) j) : ℚ) := hS.err i hi (Or.inl h) j

lemma leakyRR_zero (a : ℚ) : leakyRR a 0 = 0 := by simp [leakyRR]

lemma at0_leaky (a : ℚ) (x : Array ℝ) (j : ℕ) :
    at0 (x.map (leakyRR a)) j = leakyRR a (at0 x j) := by
  rw [at0_map]
  split_ifs with h
  · rfl
  · rw [at0_out (x := x) (by omega), leakyRR_zero]

lemma relu_leaky (x : Array ℝ) : x.map (max 0) = x.map (leakyRR 0) := by
  congr 1; funext t; unfold leakyRR
  split_ifs with ht
  · exact max_eq_right ht
  · simp [max_eq_left (not_le.1 ht).le]

lemma planeV_one (s j : ℕ) (d c : ℚ) :
    planeV vals ([(s, j, d)], c) = d * at0 (node vals s) j + c := by simp [planeV]

lemma planeV_two (a b j : ℕ) (p q c : ℚ) : planeV vals ([(a, j, p), (b, j, q)], c) =
    p * at0 (node vals a) j + q * at0 (node vals b) j + c := by simp [planeV, add_assoc]

/-- **The plane of an entry is below its multiple**, for every operation, whatever is given. -/
theorem planeOf_le {st : State} (hS : Good ops st vals) (hi : i < ops.size)
    (hsz : isSoft (ops.getD i default) = true →
      (node vals (i + 1)).size = ((ops.getD i default).evalR vals).size) (g : Given) (j : ℕ)
    (A : ℚ) :
    planeV vals (planeOf st i (ops.getD i default) g (softOf st.bs (ops.getD i default)) j A) ≤
      A * at0 (node vals (i + 1)) j := by
  have hB := hS.box
  have herr := err_at hS hi
  have hline := hS.line i hi
  have hok := hS.ok i hi
  have hsoft := hS.err i hi
  have hexact := fun h => hS.soft h i hi
  have hown : ∀ A : ℚ, planeV vals ([], lowAt (nodeB st.bs (i + 1)).1 (nodeB st.bs (i + 1)).2 j A) ≤
      A * at0 (node vals (i + 1)) j := fun A => by
    rw [planeV_nil]; exact lowAt_le (hB (i + 1)) j A
  generalize ops.getD i default = op at *
  have leaky : ∀ (a : ℚ) (s : ℕ), isSmooth op = false → op.evalR vals =
      (node vals s).map (leakyRR a) →
      planeV vals ([(s, j, pickAt g j (leakySlope a A (at0 (nodeB st.bs s).1 j)
        (at0 (nodeB st.bs s).2 j)))], leakyConst a A (pickAt g j (leakySlope a A
          (at0 (nodeB st.bs s).1 j) (at0 (nodeB st.bs s).2 j))) (at0 (nodeB st.bs s).1 j)
            (at0 (nodeB st.bs s).2 j) - _root_.Englib.Float.qabs A *
              ofGrid (at0 (st.er.getD i #[]) j)) ≤ A * at0 (node vals (i + 1)) j := by
    intro a s h1 h2
    have h3 := err_mul (A := A) (herr h1 j)
    rw [h2, at0_leaky] at h3
    have h4 := (hB s).2.2 j
    generalize pickAt g j _ = d
    have h5 := leakyConst_le (a := a) (A := A) (d := d) h4.1 h4.2
    rw [planeV_one]
    push_cast at h3 ⊢
    linarith
  have curve : ∀ s, lineSrc op = some s →
      planeV vals (linePlane s (nodeB st.bs (i + 1)) ((st.ls.getD i #[]).getD j none)
        (pickAt g j 1) j A) ≤ A * at0 (node vals (i + 1)) j := fun s h =>
    linePlane_le (hB (i + 1)) (fun r hr => hline s h j r hr) _ A
  have soft : ∀ (s n : ℕ), isSoft op = true →
      (0 < n → SoftHolds n (node vals s) (op.evalR vals)) →
      ∀ rows, (n ≠ 0 → rows = softRows n (nodeB st.bs s).1 (nodeB st.bs s).2) →
      planeV vals (softPlane s rows n (ofGrid (at0 (st.er.getD i #[]) j)) (nodeB st.bs (i + 1))
        (if ((st.soft || !(st.er.getD i #[]).isEmpty) &&
          decide (j < (nodeB st.bs s).1.size)) = true then pickAt g j 0 else 0) j A) ≤
            A * at0 (node vals (i + 1)) j := by
    intro s n h1 h2 rows h3
    by_cases hn : n = 0
    · subst hn
      simp only [softPlane, or_true, ite_true]
      exact hown A
    rw [h3 hn]
    refine softPlane_le (hB s) (hB (i + 1)) (t := op.evalR vals) (fun hf => ?_) A
    split_ifs at hf with hc
    · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
      refine ⟨(hB s).1 ▸ hc.2, h2 (Nat.pos_of_ne_zero hn), ?_⟩
      cases hE : (st.er.getD i #[]).isEmpty with
      | false => exact hsoft (Or.inr ⟨h1, hE⟩) j
      | true =>
        rw [hexact (hc.1.resolve_right (by rw [hE]; decide)) h1, Array.isEmpty_iff.1 hE]
        simp [ofGrid, at0]
    · exact absurd rfl hf
  cases op with
  | affine s rows b => exact hown A
  | add a b => exact hown A
  | relu s => exact leaky 0 s rfl (relu_leaky _)
  | leaky s a => exact leaky a s rfl rfl
  | maxpool s groups =>
    by_cases hj : j < groups.size
    · have h3 := err_mul (A := A) (herr rfl j)
      rw [GOp.evalR, at0_map', dite_eq_left_of_eq_true (eq_true hj)] at h3
      refine (le_of_eq ?_).trans ((maxPlane_le (hB s) (g := groups[j]) (pickAt g j 1) _ _).trans h3)
      simp [planeOf, hj]
    · refine (le_of_eq ?_).trans (hown A)
      simp [planeOf, hj]
  | mul a b =>
    simp only [planeOf]
    have hs : (node vals a).size = (node vals b).size := by
      rw [← (hB a).1, ← (hB b).1]; simpa [GOp.fits] using hok
    have h3 := err_mul (A := A) (herr rfl j)
    have h4 : at0 (GOp.evalR vals (.mul a b)) j = at0 (node vals a) j * at0 (node vals b) j := by
      rw [GOp.evalR, at0_zipWith']
      split_ifs with hj
      · rfl
      · rw [at0_out (x := node vals a) (by omega)]; ring
    rw [h4] at h3
    have h5 := (hB a).2.2 j
    have h6 := (hB b).2.2 j
    generalize pickAt g (2 * j) _ = p
    generalize pickAt g (2 * j + 1) _ = q
    have h7 := ProductLine.mulConst_le (A := A) (d := p) (e := q) h5.1 h5.2 h6.1 h6.2
    rw [planeV_two]
    push_cast at h3 h7 ⊢
    linarith
  | square s =>
    simp only [planeOf]
    have h3 := err_mul (A := A) (herr rfl j)
    have h4 : at0 (GOp.evalR vals (.square s)) j = at0 (node vals s) j * at0 (node vals s) j := by
      rw [GOp.evalR, at0_map]
      split_ifs with hj
      · rfl
      · rw [at0_out (x := node vals s) (by omega)]; ring
    rw [h4] at h3
    have h5 := (hB s).2.2 j
    generalize pickAt g j _ = d
    have h7 := ProductLine.squareConst_le (A := A) (d := d) h5.1 h5.2
    rw [planeV_one]
    push_cast at h3 h7 ⊢
    linarith
  | sigmoid s => exact curve s rfl
  | tanh s => exact curve s rfl
  | exp s => exact curve s rfl
  | recip s => exact curve s rfl
  | sin s => exact curve s rfl
  | cos s => exact curve s rfl
  | softmax s =>
    refine soft s (nodeB st.bs s).1.size rfl (fun _ => ?_) _ (fun _ => rfl)
    rw [(hB s).1]; exact softHolds_one _
  | softrows s n =>
    refine soft s n rfl (fun _ => softHolds_rows n _) _ (fun h => ?_)
    simp only [softOf, ite_eq_right h]

/-! ### The cells of an operation -/

/-- A cell that reads earlier entries and holds for entry `n`. -/
def Both (vals : Array (Array ℝ)) (n : ℕ) (c : Cell) : Prop := c.Wf n ∧ c.Ok n (Z vals)

/-- Every entry of node `i + 1` has a cell that holds. -/
def NodeOk (vals : Array (Array ℝ)) (i : ℕ) (cs : Array Cell) : Prop :=
  cs.size = (node vals (i + 1)).size ∧
    ∀ j < cs.size, Both vals (F vals (i + 1) + j) (cs.getD j default)

lemma entries_ok {own : Array ℚ × Array ℚ} (ho : BoxA own.1 own.2 (node vals (i + 1)))
    {c : ℕ → Cell} (h : ∀ j < (node vals (i + 1)).size, Both vals (F vals (i + 1) + j) (c j)) :
    NodeOk vals i ((Array.range own.1.size).map c) := by
  refine ⟨by simp [ho.1], fun j hj => ?_⟩
  have hj' : j < own.1.size := by simpa using hj
  have : ((Array.range own.1.size).map c).getD j default = c j := by
    simp [Array.getD_eq_getD_getElem?, hj']
  rw [this]
  exact h j (ho.1 ▸ hj')

lemma foldl_max_le {α : Type} (f : α → ℕ) (l : List α) {a : α} (h : a ∈ l) :
    f a ≤ l.foldl (fun m a => max m (f a)) 0 := (Sweep.le_foldl_max f l 0).2 a h

/-- No entry of a box is larger than its size. -/
lemma boxSize_le {b : Array ℚ × Array ℚ} {x : Array ℝ} (h : BoxA b.1 b.2 x) (j : ℕ) :
    |at0 x j| ≤ (boxSize b : ℕ) := by
  by_cases hj : j < x.size
  swap
  · rw [at0_out (by omega)]; simp
  have hl : j < b.1.size := h.1 ▸ hj
  have hu : j < b.2.size := h.2.1 ▸ hj
  have h1 : (-at0 b.1 j).ceil.toNat ≤ boxSize b := by
    refine le_trans ?_ (le_max_left _ _)
    rw [← Array.foldl_toList]
    refine foldl_max_le (fun l : ℚ => (-l).ceil.toNat) _ ?_
    rw [at0_eq, dite_eq_left_of_eq_true (eq_true hl)]; exact Array.getElem_mem_toList hl
  have h2 : (at0 b.2 j).ceil.toNat ≤ boxSize b := by
    refine le_trans ?_ (le_max_right _ _)
    rw [← Array.foldl_toList]
    refine foldl_max_le (fun u : ℚ => u.ceil.toNat) _ ?_
    rw [at0_eq, dite_eq_left_of_eq_true (eq_true hu)]; exact Array.getElem_mem_toList hu
  have key : ∀ q : ℚ, (q : ℝ) ≤ (q.ceil.toNat : ℕ) := fun q => by
    have a1 : q ≤ (q.ceil : ℚ) := Rat.le_ceil
    have a2 : (q.ceil : ℤ) ≤ (q.ceil.toNat : ℕ) := Int.self_le_toNat _
    have a3 : q ≤ ((q.ceil.toNat : ℕ) : ℚ) := a1.trans (by exact_mod_cast a2)
    exact_mod_cast a3
  have b1 := key (-at0 b.1 j)
  have b2 := key (at0 b.2 j)
  have c1 : (((-at0 b.1 j).ceil.toNat : ℕ) : ℝ) ≤ boxSize b := by exact_mod_cast h1
  have c2 : (((at0 b.2 j).ceil.toNat : ℕ) : ℝ) ≤ boxSize b := by exact_mod_cast h2
  have := h.2.2 j
  push_cast at b1
  rw [abs_le]
  constructor <;> linarith

lemma foldl_top (row : List (ℕ × ℚ)) : ∀ (t : ℕ), t ≤ row.foldl (fun t p => max t (p.1 + 1)) t ∧
    ∀ p ∈ row, p.1 < row.foldl (fun t p => max t (p.1 + 1)) t := by
  induction row with
  | nil => simp
  | cons p row ih =>
    intro t
    obtain ⟨h1, h2⟩ := ih (max t (p.1 + 1))
    refine ⟨(le_max_left _ _).trans h1, fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact Nat.lt_of_succ_le ((le_max_right _ _).trans h1)
    · exact h2 q hq

lemma foldl_dev (row : List (ℕ × ℚ)) : ∀ t : ℕ,
    row.foldl (fun t p => if exactQ fracBits p.2 then t else t + 1) t =
      t + (row.map fun p => if exactQ fracBits p.2 then 0 else 1).sum := by
  induction row with
  | nil => simp
  | cons p row ih =>
    intro t
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    split_ifs <;> omega

/-- **A rounded row is near the row**: by at most `X` for each weight that is not exact. -/
lemma frow_near {row : Array (ℕ × ℚ)} {s X : ℕ} {x : Array ℝ} (hx : ∀ j, |at0 x j| ≤ X)
    (hz : ∀ j < (frow row).top, z (s + j) = at0 x j) :
    |dotZ z s (frow row).row.toList - 2 ^ fracBits * sdotR row x| ≤ ((frow row).dev * X : ℕ) := by
  have ht := (foldl_top row.toList 0).2
  simp only [frow, ← Array.foldl_toList] at hz ⊢
  rw [foldl_dev, sdotR_eq, Array.toList_map, Nat.zero_add]
  generalize List.foldl (fun t p => max t (p.1 + 1)) 0 row.toList = top at ht hz
  generalize row.toList = l at ht
  induction l with
  | nil => simp [dotZ]
  | cons p ps ih =>
    replace ih := ih fun q hq => ht q (by simp [hq])
    have h1 := hz p.1 (ht p (by simp))
    unfold dotZ at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    rw [h1]
    have h2 : |((dn fracBits p.2 : ℤ) : ℝ) * at0 x p.1 - 2 ^ fracBits * (p.2 * at0 x p.1)| ≤
        ((if exactQ fracBits p.2 then 0 else 1 : ℕ) : ℝ) * X := by
      split_ifs with he
      · rw [dn_exact he, show (p.2 : ℝ) * 2 ^ fracBits * at0 x p.1 -
          2 ^ fracBits * (p.2 * at0 x p.1) = 0 by ring]; simp
      · have a1 := dn_le fracBits p.2
        have a2 := lt_dn fracBits p.2
        have a3 : ((dn fracBits p.2 : ℤ) : ℝ) * at0 x p.1 - 2 ^ fracBits * (p.2 * at0 x p.1) =
            (((dn fracBits p.2 : ℤ) : ℝ) - p.2 * 2 ^ fracBits) * at0 x p.1 := by ring
        rw [a3, abs_mul]
        have a4 : |((dn fracBits p.2 : ℤ) : ℝ) - p.2 * 2 ^ fracBits| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith
        have := mul_le_mul a4 (hx p.1) (abs_nonneg _) zero_le_one
        simpa using this
    have h3 := abs_add_le (((dn fracBits p.2 : ℤ) : ℝ) * at0 x p.1 -
      2 ^ fracBits * (p.2 * at0 x p.1)) ((List.map (fun p : ℕ × ℤ => (p.2 : ℝ) * z (s + p.1))
        (List.map (fun p : ℕ × ℚ => (p.1, dn fracBits p.2)) ps)).sum -
          2 ^ fracBits * (List.map (fun p : ℕ × ℚ => (p.2 : ℝ) * at0 x p.1) ps).sum)
    push_cast at ih h2 ⊢
    refine le_trans (le_of_eq ?_) (h3.trans (add_le_add h2 ih) |>.trans (le_of_eq ?_))
    · congr 1; ring
    · ring

lemma affineCell_ok {s : ℕ} {row : Array (ℕ × ℚ)} {b e l u : ℚ} {x : Array ℝ} {X m : ℕ}
    (hn : s + m ≤ n) (hx : ∀ j, |at0 x j| ≤ X) (hz : ∀ j < m, z (s + j) = at0 x j)
    (hb : (l : ℝ) ≤ z n ∧ z n ≤ u) (h : |z n - (b + sdotR row x)| ≤ e) :
    (affineCell s m X (frow row) b e l u).Wf n ∧ (affineCell s m X (frow row) b e l u).Ok n z := by
  unfold affineCell
  split_ifs with ht
  swap
  · exact boxCell_ok hb
  have h1 := frow_near (row := row) hx (z := z) (s := s) fun j hj => hz j (by omega)
  have h2 := dn_le fracBits (b - e)
  have h3 := dn_le fracBits (-b - e)
  push_cast at h1 h2 h3
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨a3, a4⟩ := abs_le.1 h
  have hp : (0 : ℝ) < 2 ^ fracBits := by positivity
  have a5 := mul_le_mul_of_nonneg_left a3 hp.le
  have a6 := mul_le_mul_of_nonneg_left a4 hp.le
  refine ⟨⟨fun p hp => ?_, fun h => absurd h (by simp), le_rfl, fun h => absurd h (by simp)⟩,
    ⟨?_, ?_, below_ok hb.1⟩⟩
  · have ht' := (foldl_top row.toList 0).2
    simp only [frow, Array.toList_map, List.mem_map, ← Array.foldl_toList] at hp ht ⊢
    obtain ⟨q, hq, rfl⟩ := hp
    have := ht' q hq
    dsimp only
    omega
  · push_cast; nlinarith
  · simp only [ite_true]; push_cast; nlinarith

/-- **The cells of an operation hold.** -/
theorem cellsOf_ok (h : KOk ops vals (i + 1) k) (hi : i < ops.size)
    (hr : ∀ s ∈ reads (ops.getD i default), s ≤ i)
    (hsz : isSoft (ops.getD i default) = true →
      (node vals (i + 1)).size = ((ops.getD i default).evalR vals).size)
    (ps : List (ℕ × ℚ)) :
    NodeOk vals i (cellsOf (frowsOf ops) ps k i (ops.getD i default)) := by
  have hB := h.st.box
  have hown := hB (i + 1)
  have herr := err_at h.st hi
  have hbox : ∀ j < (node vals (i + 1)).size,
      ((at0 (nodeB k.st.bs (i + 1)).1 j : ℚ) : ℝ) ≤ Z vals (F vals (i + 1) + j) ∧
        Z vals (F vals (i + 1) + j) ≤ ((at0 (nodeB k.st.bs (i + 1)).2 j : ℚ) : ℝ) := fun j hj => by
    rw [Z_at hj]; exact hown.2.2 j
  have plane : ∀ g : Given, ∀ j < (node vals (i + 1)).size, Both vals (F vals (i + 1) + j)
      (planeCell k i (at0 (nodeB k.st.bs (i + 1)).1 j) (at0 (nodeB k.st.bs (i + 1)).2 j)
        (planeOf k.st i (ops.getD i default) g (softOf k.st.bs (ops.getD i default)) j 1)
        (planeOf k.st i (ops.getD i default) g (softOf k.st.bs (ops.getD i default)) j (-1))) := by
    intro g j hj
    have h1 := planeOf_le h.st hi hsz g j 1
    have h2 := planeOf_le h.st hi hsz g j (-1)
    refine planeCell_ok h (by omega) (by omega) (hbox j hj) ?_ ?_
    · rw [Z_at hj]; simpa using h1
    · rw [Z_at hj]; simpa using h2
  have hrows : ∀ s rows b, ops.getD i default = .affine s rows b →
      (frowsOf ops).getD i #[] = rows.map frow := by
    intro s rows b hop
    have : ops[i]? = some (.affine s rows b) := by
      rw [Array.getElem?_eq_getElem hi]
      simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi] using hop
    simp [frowsOf, Array.getD_eq_getD_getElem?, this]
  have hok := h.st.ok i hi
  generalize ops.getD i default = op at *
  have leaky : ∀ (a : ℚ) (s : ℕ), s ≤ i → isSmooth op = false →
      op.evalR vals = (node vals s).map (leakyRR a) →
      ∀ g : Given, ∀ j < (node vals (i + 1)).size, Both vals (F vals (i + 1) + j)
        (if j < (nodeB k.st.bs s).1.size ∧ 0 ≤ at0 (nodeB k.st.bs s).1 j then
          sumCell #[k.at s j] (ofGrid (at0 (k.st.er.getD i #[]) j))
            (at0 (nodeB k.st.bs (i + 1)).1 j)
        else if at0 (nodeB k.st.bs s).2 j ≤ 0 ∧ a = 0 then
          sumCell #[] (ofGrid (at0 (k.st.er.getD i #[]) j)) (at0 (nodeB k.st.bs (i + 1)).1 j)
        else planeCell k i (at0 (nodeB k.st.bs (i + 1)).1 j) (at0 (nodeB k.st.bs (i + 1)).2 j)
          (planeOf k.st i op g (softOf k.st.bs op) j 1)
          (planeOf k.st i op g (softOf k.st.bs op) j (-1))) := by
    intro a s hs h1 h2 g j hj
    have h3 := herr h1 j
    rw [h2, at0_leaky, ← Z_at hj] at h3
    have h4 := (hB s).2.2 j
    split_ifs with c1 c2
    · have hjs : j < (node vals s).size := (hB s).1 ▸ c1.1
      have hk : k.at s j = F vals s + j := h.at_eq (by omega)
      refine sumCell_ok (fun t ht => ?_) (hbox j hj).1 ?_
      · simp only [List.mem_singleton] at ht
        rw [ht, hk]
        exact (F_lt hjs (show s < i + 1 by omega)).trans_le (by omega)
      · have : (0 : ℝ) ≤ at0 (node vals s) j := le_trans (by exact_mod_cast c1.2) h4.1
        simpa [hk, Z_at hjs, leakyRR, this] using h3
    · refine sumCell_ok (by simp) (hbox j hj).1 ?_
      have h5 : at0 (node vals s) j ≤ 0 := h4.2.trans (by exact_mod_cast c2.1)
      have h6 : leakyRR a (at0 (node vals s) j) = 0 := by
        unfold leakyRR
        split_ifs with h7
        · exact le_antisymm h5 h7
        · rw [c2.2]; simp
      rw [h6] at h3
      simpa using h3
    · exact plane g j hj
  cases op with
  | affine s rows b =>
    unfold cellsOf
    dsimp only
    rw [hrows s rows b rfl]
    refine entries_ok hown fun j hj => ?_
    have hs : s ≤ i := hr s (by simp [reads])
    split_ifs with hc
    · have h6 : j < rows.size := by simpa using hc.1
      have h3 := herr rfl j
      have h4 : (rows.map frow).getD j default = frow (rows.getD j #[]) := by
        simp [Array.getD_eq_getD_getElem?, h6]
      have h5 : at0 (GOp.evalR vals (.affine s rows b)) j =
          ((at0 b j : ℚ) : ℝ) + sdotR (rows.getD j #[]) (node vals s) := by
        rw [GOp.evalR, at0_zipWith, dite_eq_left_of_eq_true (eq_true ⟨h6, hc.2⟩), at0_eq b,
          dite_eq_left_of_eq_true (eq_true hc.2)]
        simp [Array.getD_eq_getD_getElem?, h6]
      rw [h4]
      refine affineCell_ok (x := node vals s) ?_ (boxSize_le (hB s)) (fun t ht => ?_) (hbox j hj) ?_
      · rw [h.off s (by omega), (hB s).1, ← F_succ]
        exact (F_mono (show s + 1 ≤ i + 1 by omega)).trans (by omega)
      · rw [h.off s (by omega)]; exact Z_at ((hB s).1 ▸ ht)
      · rw [Z_at hj, ← h5]; exact h3
    · exact boxCell_ok (hbox j hj)
  | add a b =>
    unfold cellsOf
    dsimp only
    refine entries_ok hown fun j hj => ?_
    have ha : a ≤ i := hr a (by simp [reads])
    have hb : b ≤ i := hr b (by simp [reads])
    have hs : (node vals a).size = (node vals b).size := by
      rw [← (hB a).1, ← (hB b).1]; simpa [GOp.fits] using hok
    split_ifs with hc
    · have hja : j < (node vals a).size := (hB a).1 ▸ hc
      have hjb : j < (node vals b).size := hs ▸ hja
      have h3 := herr rfl j
      rw [GOp.evalR, at0_zipWith', ite_eq_left ⟨hja, hjb⟩, ← Z_at hj, ← Z_at hja, ← Z_at hjb] at h3
      have ka : k.at a j = F vals a + j := h.at_eq (by omega)
      have kb : k.at b j = F vals b + j := h.at_eq (by omega)
      refine sumCell_ok (fun t ht => ?_) (hbox j hj).1 ?_
      · have g1 := F_lt hja (show a < i + 1 by omega)
        have g2 := F_lt hjb (show b < i + 1 by omega)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> omega
      · simpa [ka, kb] using h3
    · exact boxCell_ok (hbox j hj)
  | relu s =>
    unfold cellsOf
    dsimp only
    exact entries_ok hown fun j hj =>
      leaky 0 s (hr s (by simp [reads])) rfl (relu_leaky _) _ j hj
  | leaky s a =>
    unfold cellsOf
    dsimp only
    exact entries_ok hown fun j hj => leaky a s (hr s (by simp [reads])) rfl rfl _ j hj
  | _ =>
    unfold cellsOf
    dsimp only
    exact entries_ok hown fun j hj => plane _ j hj

/-! ### What is known, node by node -/

/-- The input. -/
lemma start_ok {st : State} (hS : Good ops st vals) : KOk ops vals 1 (start st) := by
  have h0 := hS.box 0
  have hF : F vals 1 = (node vals 0).size := by rw [F_succ, F, firstOf_zero, Nat.zero_add]
  have hF0 : F vals 0 = 0 := firstOf_zero _
  have key : ∀ n < (node vals 0).size, Z vals n = at0 (node vals 0) n := fun n hn => by
    have := Z_at hn; rwa [hF0, Nat.zero_add] at this
  have hcell : ∀ n < (start st).cells.size, Both vals n ((start st).cells.getD n default) := by
    intro n hn
    have hn' : n < (nodeB st.bs 0).1.size := by simpa [start] using hn
    have : (start st).cells.getD n default =
        boxCell (at0 (nodeB st.bs 0).1 n) (at0 (nodeB st.bs 0).2 n) := by
      simp [start, Array.getD_eq_getD_getElem?, hn']
    rw [this]
    exact boxCell_ok (by rw [key n (h0.1 ▸ hn')]; exact h0.2.2 n)
  refine ⟨hS, fun i hi => ?_, rfl, by simp [start, hF, h0.1], fun n hn => (hcell n hn).1,
    fun n hn => (hcell n hn).2, by simp [start, hF, h0.1], fun n hn => ?_⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
    · simp [start, hF0]
    · simp [start, hF, h0.1]
  · rw [hF] at hn
    rw [key n hn]; exact (h0.2.2 n).1

/-- What an operation needs for its cells. -/
def OpOk (ops : Array GOp) (vals : Array (Array ℝ)) : Prop :=
  ∀ i < ops.size, (∀ s ∈ reads (ops.getD i default), s ≤ i) ∧
    (isSoft (ops.getD i default) = true →
      (node vals (i + 1)).size = ((ops.getD i default).evalR vals).size)

lemma opOk_of_run {ar : Arith} (hR : Run ar ops vals) : OpOk ops vals :=
  fun i hi => ⟨hR.before i hi, hR.size i hi⟩

/-- One more node. -/
lemma extend_ok (hO : OpOk ops vals) (hi : i < ops.size) (h : KOk ops vals (i + 1) k)
    (sl : Array (List (ℕ × ℚ))) : KOk ops vals (i + 2) (extend ops (frowsOf ops) sl k i) := by
  have hc := cellsOf_ok h hi (hO i hi).1 (hO i hi).2 (sl.getD i [])
  have hown := h.st.box (i + 1)
  unfold extend
  dsimp only
  generalize cellsOf (frowsOf ops) (sl.getD i []) k i (ops.getD i default) = new at hc ⊢
  obtain ⟨hc1, hc2⟩ := hc
  have hF : F vals (i + 2) = F vals (i + 1) + (node vals (i + 1)).size := F_succ _
  have hcell : ∀ n < (k.cells ++ new).size, Both vals n ((k.cells ++ new).getD n default) := by
    intro n hn
    rw [Array.size_append] at hn
    by_cases hlt : n < k.cells.size
    · have : (k.cells ++ new).getD n default = k.cells.getD n default := by
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_append, hlt]
      rw [this]; exact ⟨h.wf n hlt, h.ok n hlt⟩
    · have : (k.cells ++ new).getD n default = new.getD (n - k.cells.size) default := by
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_append, hlt]
      rw [this]
      have h1 := hc2 (n - k.cells.size) (by omega)
      rwa [← h.size, show k.cells.size + (n - k.cells.size) = n by omega] at h1
  refine ⟨h.st, fun s hs => ?_, by simp [h.offS], by rw [Array.size_append, h.size, hc1, hF],
    fun n hn => (hcell n hn).1, fun n hn => (hcell n hn).2,
    by rw [Array.size_append, h.loS, hown.1, hF], fun n hn => ?_⟩
  · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, h.offS]
    split_ifs with hs'
    · have := h.off (i + 1) le_rfl
      rw [Array.getD_eq_getD_getElem?] at this
      rw [Option.getD_some, this, hs', hown.1, ← hF]
    · have := h.off s (by omega)
      rwa [Array.getD_eq_getD_getElem?] at this
  · by_cases hlt : n < F vals (i + 1)
    · have : at0 (k.lo ++ (nodeB k.st.bs (i + 1)).1) n = at0 k.lo n := by
        simp [at0, Array.getD_eq_getD_getElem?, Array.getElem?_append, h.loS, hlt]
      rw [this]; exact h.lo n hlt
    · have : at0 (k.lo ++ (nodeB k.st.bs (i + 1)).1) n =
          at0 (nodeB k.st.bs (i + 1)).1 (n - F vals (i + 1)) := by
        simp [at0, Array.getD_eq_getD_getElem?, Array.getElem?_append, h.loS, hlt]
      have hj : n - F vals (i + 1) < (node vals (i + 1)).size := by omega
      have h2 := Z_at hj
      rw [show F vals (i + 1) + (n - F vals (i + 1)) = n by omega] at h2
      rw [this, h2]; exact (hown.2.2 _).1

/-- A property that each node of a list of operations passes on. -/
lemma foldl_nodes {α : Type} (P : ℕ → α → Prop) (f : α → ℕ → α) {a : α} (h0 : P 1 a) :
    ∀ n : ℕ, (∀ i < n, ∀ a, P (i + 1) a → P (i + 2) (f a i)) →
      P (n + 1) ((List.range n).foldl f a)
  | 0, _ => h0
  | n + 1, h => by
    rw [List.range_succ, List.foldl_append]
    exact h n (Nat.lt_succ_self n) _ (foldl_nodes P f h0 n fun i hi => h i (by omega))

lemma knownOf_ok (hO : OpOk ops vals) {st : State} (hS : Good ops st vals) :
    KOk ops vals (ops.size + 1) (knownOf ops (frowsOf ops) st) :=
  foldl_nodes (fun m k => KOk ops vals m k) _ (start_ok hS) _
    fun _ hi _ h => extend_ok hO hi h _

/-- The state may be replaced by another true one. -/
lemma KOk.with_st (h : KOk ops vals m k) {st : State} (hS : Good ops st vals) :
    KOk ops vals m { k with st := st } :=
  ⟨hS, h.off, h.offS, h.size, h.wf, h.ok, h.loS, h.lo⟩

/-! ### Narrower boxes -/

lemma pairUp_mem (z : ℕ → ℝ) (o : ℕ) : ∀ (js : List ℕ) (vs : List ℤ),
    (∀ i j, js[i]? = some j → ((vs.getD (2 * i) 0 : ℤ) : ℝ) ≤ 2 ^ formBits * z (o + j) ∧
      ((vs.getD (2 * i + 1) 0 : ℤ) : ℝ) ≤ -(2 ^ formBits * z (o + j))) →
    ∀ q ∈ pairUp js vs, q.1 ∈ js ∧ (q.2.1 : ℝ) ≤ z (o + q.1) ∧ z (o + q.1) ≤ q.2.2
  | [], vs, _, q, hq => by simp [pairUp] at hq
  | j :: js, [], _, q, hq => by simp [pairUp] at hq
  | j :: js, [a], _, q, hq => by simp [pairUp] at hq
  | j :: js, a :: b :: vs, h, q, hq => by
    rw [pairUp] at hq
    rcases List.mem_cons.1 hq with rfl | hq
    · obtain ⟨h1, h2⟩ := h 0 j rfl
      simp only [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ] at h1 h2
      have hp : (0 : ℝ) < 2 ^ formBits := by positivity
      have e : ∀ x : ℤ, ((mkRat x (2 ^ formBits) : ℚ) : ℝ) = x / 2 ^ formBits := fun x => by
        rw [← Rat.divInt_ofNat, Rat.divInt_eq_div]; push_cast; rfl
      refine ⟨by simp, ?_, ?_⟩
      · refine le_trans (by exact_mod_cast _root_.Englib.Float.downQ_le _) (b := ((mkRat a
          (2 ^ formBits) : ℚ) : ℝ)) ?_
        rw [e, div_le_iff₀ hp]; linarith
      · refine le_trans ?_ (show ((mkRat (-b) (2 ^ formBits) : ℚ) : ℝ) ≤ _ by
          exact_mod_cast _root_.Englib.Float.le_upQ _)
        rw [e, le_div_iff₀ hp]; push_cast; linarith
    · obtain ⟨h1, h2⟩ := pairUp_mem z o js vs (fun i j' hj => by
        have := h (i + 1) j' (by simpa using hj)
        simpa [show 2 * (i + 1) = 2 * i + 1 + 1 by ring] using this) q hq
      exact ⟨by simp [h1], h2⟩

/-- The forms of a list of entries: `x` and `−x` for each. -/
lemma pairs_get (o : ℕ) : ∀ (js : List ℕ) (i j : ℕ), js[i]? = some j →
    (js.flatMap fun j => ([(#[(o + j, 2 ^ formBits)], 0), (#[(o + j, -2 ^ formBits)], 0)] :
      List Lin))[2 * i]? = some (#[(o + j, 2 ^ formBits)], 0) ∧
    (js.flatMap fun j => ([(#[(o + j, 2 ^ formBits)], 0), (#[(o + j, -2 ^ formBits)], 0)] :
      List Lin))[2 * i + 1]? = some (#[(o + j, -2 ^ formBits)], 0)
  | [], i, j, h => by simp at h
  | j' :: js, 0, j, h => by
    obtain rfl : j' = j := by simpa using h
    simp
  | j' :: js, i + 1, j, h => by
    have := pairs_get o js i j (by simpa using h)
    simpa [show 2 * (i + 1) = 2 * i + 1 + 1 by ring] using this

/-- **Ranges found in one sweep are true.** -/
lemma sweepRanges_mem (h : KOk ops vals m k) {o : ℕ} {js : List ℕ} {rs : List (ℕ × ℚ × ℚ)}
    (hr : sweepRanges k.cells o js = some rs) :
    ∀ q ∈ rs, q.1 ∈ js ∧ (q.2.1 : ℝ) ≤ Z vals (o + q.1) ∧ Z vals (o + q.1) ≤ q.2.2 := by
  unfold sweepRanges at hr
  obtain ⟨vs, hv, rfl⟩ := Option.map_eq_some_iff.1 hr
  obtain ⟨-, h2⟩ := Sweep.run_le (z := Z vals)
    (step := fun n => .cell (k.cells.getD n default)) (fun n hn => h.wf n hn) hv
  refine pairUp_mem (Z vals) o js vs fun i j hj => ?_
  obtain ⟨g1, g2⟩ := pairs_get o js i j hj
  have a1 := h2 _ _ g1 fun n hn => h.ok n hn
  have a2 := h2 _ _ g2 fun n hn => h.ok n hn
  simp only [dotZ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at a1 a2
  push_cast at a1 a2
  constructor
  · simpa using a1
  · simpa using a2

/-- **Ranges found by the quick way are true.** -/
lemma rangesOf_mem {ar : Arith} (hR : Run ar ops vals) (h : KOk ops vals (i + 1) k)
    (hi : i ≤ ops.size) (sl : Array (List (ℕ × ℚ))) {js : List ℕ}
    (hj : ∀ j ∈ js, j < (node vals i).size) :
    ∀ q ∈ rangesOf ops (tabOf ops) sl k i js,
      (q.2.1 : ℝ) ≤ at0 (node vals i) q.1 ∧ at0 (node vals i) q.1 ≤ q.2.2 := by
  intro q hq
  unfold rangesOf at hq
  rw [Par.map_eq, List.mem_flatten] at hq
  obtain ⟨rs, hrs, hq⟩ := hq
  obtain ⟨ch, hch, rfl⟩ := List.mem_map.1 hrs
  have hch' : ∀ j ∈ ch, j ∈ js := fun j hj => by
    rw [← Par.flatten_chunks (Sweep.together / 2) js]; exact List.mem_flatten.2 ⟨ch, hch, hj⟩
  cases hs : sweepRanges k.cells (k.off.getD i 0) ch with
  | none =>
    rw [hs, Option.getD_none] at hq
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hq
    exact entryRange_mem hR h.st sl hi j
  | some rs =>
    rw [hs, Option.getD_some] at hq
    obtain ⟨h1, h2⟩ := sweepRanges_mem h hs q hq
    rwa [h.off i (by omega), Z_at (hj _ (hch' _ h1))] at h2

lemma wanted_lt {bs : Boxes} {i : ℕ} : ∀ j ∈ wanted ops bs i, j < (nodeB bs i).1.size := by
  intro j hj
  unfold wanted at hj
  dsimp only at hj
  split_ifs at hj
  · simp at hj
  · exact List.mem_range.1 hj
  · exact List.mem_range.1 (List.mem_of_mem_filter hj)
  · simp at hj

/-- One node of the quick ranges. -/
lemma stepFast_ok {ar : Arith} (hR : Run ar ops vals) (sl : Array (List (ℕ × ℚ)))
    (hi : i < ops.size) (h : KOk ops vals (i + 1) k) :
    KOk ops vals (i + 2) (stepFast ar ops (tabOf ops) (frowsOf ops) sl k i) := by
  have h1 := extend_ok (opOk_of_run hR) hi (h.with_st (again_inv hR h.st hi)) sl
  unfold stepFast
  dsimp only
  generalize extend ops (frowsOf ops) sl _ i = k1 at h1 ⊢
  have key : KOk ops vals (i + 2) { k1 with st := { k1.st with
      bs := (rangesOf ops (tabOf ops) sl k1 (i + 1) (wanted ops k1.st.bs (i + 1))).foldl
        (fun bs q => narrow bs (i + 1) q.1 q.2) k1.st.bs } } := by
    refine h1.with_st ?_
    obtain ⟨a1, a2⟩ := foldl_narrow_inv (i + 1) _ (rangesOf_mem hR h1 (by omega) sl
      fun j hj => (h1.st.box (i + 1)).1 ▸ wanted_lt j hj) h1.st.box
    exact ⟨a1, h1.st.err, h1.st.line, okAll_of_size h1.st.ok a2, h1.st.soft⟩
  split
  · exact key
  · exact key
  · exact key
  · exact h1

/-- **The boxes found by the quick way hold the values of the nodes**, and so do their cells. -/
theorem rangesFast_ok {ar : Arith} (hR : Run ar ops vals) (sl : Array (List (ℕ × ℚ))) {st : State}
    (hS : Good ops st vals) :
    KOk ops vals (ops.size + 1) (rangesFast ar ops (tabOf ops) (frowsOf ops) sl st) := by
  unfold rangesFast
  split_ifs
  · exact foldl_nodes (fun m k => KOk ops vals m k) _ (start_ok hS) _
      fun _ hi _ h => stepFast_ok hR sl hi h
  · exact knownOf_ok (opOk_of_run hR) (ranges_inv hR sl hS)

/-! ### Leaves -/

lemma foldl_spread (pos : ℕ → ℕ → ℕ) (v : ℕ → ℝ) (m : ℕ) : ∀ (ts : List (ℕ × ℕ × ℚ)) (a : Array ℤ),
    a.size = m → (∀ t ∈ ts, pos t.1 t.2.1 < m) →
      ∑ p ∈ range m, (((ts.foldl (fun a t => a.modify (pos t.1 t.2.1) (· + dn formBits t.2.2))
        a).getD p 0 : ℤ) : ℝ) * v p = ∑ p ∈ range m, ((a.getD p 0 : ℤ) : ℝ) * v p +
          (ts.map fun t => ((dn formBits t.2.2 : ℤ) : ℝ) * v (pos t.1 t.2.1)).sum
  | [], a, _, _ => by simp
  | t :: ts, a, ha, h => by
    have h1 := h t (by simp)
    rw [List.foldl_cons, foldl_spread pos v m ts _ (by simpa using ha)
      fun t' ht' => h t' (by simp [ht']), List.map_cons, List.sum_cons, ← add_assoc]
    congr 1
    have : ∀ p ∈ range m, (((a.modify (pos t.1 t.2.1) (· + dn formBits t.2.2)).getD p 0 : ℤ) : ℝ) *
        v p = ((a.getD p 0 : ℤ) : ℝ) * v p + if p = pos t.1 t.2.1 then
          ((dn formBits t.2.2 : ℤ) : ℝ) * v (pos t.1 t.2.1) else 0 := by
      intro p _
      rw [Sweep.getD_modify _ _ _ _ (by omega)]
      split_ifs with hp
      · subst hp; push_cast; ring
      · ring
    rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq' (range m) (pos t.1 t.2.1)]
    simp [h1]

/-- **A plane spread over the entries that a step reads** stays below the multiple. -/
lemma spread_le (h : KOk ops vals m k) (hi : i < m) {ss : Array (ℕ × ℕ)}
    (hs : ∀ t ∈ ss.toList, t.1 ≤ i ∧ t.2 < (node vals t.1).size) (pos : ℕ → ℕ → ℕ) {box : ℚ}
    {p : Plane} {B : ℝ} (hb : (box : ℝ) ≤ B) (hp : planeV vals p ≤ B) :
    ∑ t ∈ range (ss.map fun t => k.at t.1 t.2).size,
      (((spread k ss pos box p).1.getD t 0 : ℤ) : ℝ) * Z vals
        ((ss.map fun t => k.at t.1 t.2).getD t 0) + ((spread k ss pos box p).2 : ℤ) ≤
          2 ^ formBits * B := by
  have hw : (0 : ℝ) ≤ 2 ^ formBits := by positivity
  rw [Array.size_map]
  unfold spread
  split_ifs with hc
  swap
  · have := dn_le formBits box
    have := mul_le_mul_of_nonneg_right hb hw
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_nil,
      Option.getD_none, Int.cast_zero, zero_mul, sum_const_zero]
    linarith
  simp only [List.all_eq_true, decide_eq_true_eq] at hc
  have hc1 : ∀ t ∈ p.1, pos t.1 t.2.1 < ss.size := fun t ht => by
    by_contra hn
    have := hc t ht
    rw [Array.getElem?_eq_none (by omega)] at this
    exact absurd this (by simp)
  dsimp only
  rw [foldl_spread pos (fun t => Z vals ((ss.map fun t => k.at t.1 t.2).getD t 0)) ss.size p.1 _
    (by simp) hc1]
  have h0 : ∑ t ∈ range ss.size, (((Array.replicate ss.size (0 : ℤ)).getD t 0 : ℤ) : ℝ) *
      Z vals ((ss.map fun t => k.at t.1 t.2).getD t 0) = 0 := sum_eq_zero fun t ht => by
    simp [Array.getD_eq_getD_getElem?, mem_range.1 ht]
  rw [h0, zero_add]
  have hcst := dn_le formBits p.2
  have key : (p.1.map fun t => ((dn formBits t.2.2 : ℤ) : ℝ) *
        Z vals ((ss.map fun t => k.at t.1 t.2).getD (pos t.1 t.2.1) 0)).sum +
      (((p.1.map fun t => cost formBits t.2.2 (at0 k.lo (k.at t.1 t.2.1))).sum : ℤ) : ℝ) ≤
        2 ^ formBits * (p.1.map fun t => (t.2.2 : ℝ) * at0 (node vals t.1) t.2.1).sum := by
    clear hp hcst hc1 h0
    generalize p.1 = ts at hc
    induction ts with
    | nil => simp
    | cons t ts ih =>
      have ih := ih fun t' ht' => hc t' (by simp [ht'])
      have h1 := hc t (by simp)
      have h2 := hs _ (Array.mem_toList_iff.2 (Array.mem_of_getElem? h1))
      have h3 : k.at t.1 t.2.1 = F vals t.1 + t.2.1 := h.at_eq (by omega)
      have h4 := cost_le (b := formBits) (q := t.2.2) (h.lo _ (h3 ▸ F_lt h2.2 (by omega)))
      have h5 : (ss.map fun t => k.at t.1 t.2).getD (pos t.1 t.2.1) 0 = k.at t.1 t.2.1 := by
        simp [Array.getD_eq_getD_getElem?, h1]
      simp only [List.map_cons, List.sum_cons, Int.cast_add]
      rw [h5]
      have h6 : Z vals (k.at t.1 t.2.1) = at0 (node vals t.1) t.2.1 := by rw [h3, Z_at h2.2]
      rw [h6] at h4 ⊢
      nlinarith
  have := mul_le_mul_of_nonneg_left hp hw
  unfold planeV at this
  push_cast at key ⊢
  linarith

lemma real_eq (x : ℤ) : ((mkRat x (2 ^ formBits) : ℚ) : ℝ) * 2 ^ formBits = x := by
  rw [← Rat.divInt_ofNat, Rat.divInt_eq_div]
  push_cast
  exact div_mul_cancel₀ _ (by positivity)

/-- What a lane is made from. -/
lemma laneOf_get (o : Obl) (hi : i < ops.size) :
    ((laneOf ops o).soft.getD i (Thunk.pure #[])).get = softOf o.st.bs (ops.getD i default) := by
  simp [laneOf, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Thunk.get]

/-- **A step with a form of its own for each lane is right** in the lane of a state that is true of
the run. -/
lemma ownStep_ok (hO : OpOk ops vals) (h : KOk ops vals (ops.size + 1) k) {os : List Obl} {i j : ℕ}
    (hi : i ≤ ops.size) (hj : j < (node vals i).size) {q : Cell} (hq : Both vals (k.at i j) q) :
    (ownStep ops k (os.map (laneOf ops)).toArray i j q).Wf (k.at i j) ∧
      ∀ r o, os[r]? = some o → Good ops o.st vals →
        (ownStep ops k (os.map (laneOf ops)).toArray i j q).Ok (k.at i j) (Z vals) r := by
  have hn : k.at i j = F vals i + j := h.at_eq (by omega)
  have hlane : ∀ r o, os[r]? = some o →
      (os.map (laneOf ops)).toArray.getD r default = laneOf ops o := fun r o ho => by
    simp [Array.getD_eq_getD_getElem?, ho]
  have hbox : ∀ (o : Obl) (A : ℚ), Good ops o.st vals →
      ((lowAt (nodeB o.st.bs i).1 (nodeB o.st.bs i).2 j A : ℚ) : ℝ) ≤ A * at0 (node vals i) j :=
    fun o A hS => lowAt_le (hS.box i) j A
  unfold ownStep
  dsimp only
  cases i with
  | zero =>
    refine ⟨fun p hp => absurd hp (by simp), fun r o ho hS x => ?_⟩
    dsimp only
    rw [hlane r o ho, hn, Z_at hj]
    have h1 := hbox o (mkRat x (2 ^ formBits)) hS
    have h2 := dn_le formBits (lowAt (nodeB o.st.bs 0).1 (nodeB o.st.bs 0).2 j
      (mkRat x (2 ^ formBits)))
    have h3 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 ^ formBits by positivity)
    rw [mul_right_comm, real_eq] at h3
    simp only [List.size_toArray, List.length_nil, range_zero, sum_empty, zero_add]
    exact h2.trans h3
  | succ i =>
    dsimp only
    split_ifs with hc
    · exact ⟨hq.1, fun _ _ _ _ => hq.2⟩
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true, Bool.not_eq_false,
      Array.all_eq_true', Bool.and_eq_true, decide_eq_true_eq] at hc
    have hs : ∀ t ∈ (slots k.st.bs (ops.getD i default) j).toList,
        t.1 ≤ i ∧ t.2 < (node vals t.1).size := fun t ht => by
      have := hc.2 t (Array.mem_toList_iff.1 ht)
      rwa [h.sizeB] at this
    generalize slots k.st.bs (ops.getD i default) j = ss at hs ⊢
    refine ⟨fun p hp => ?_, fun r o ho hS x => ?_⟩
    · rw [Array.size_map] at hp
      have h1 := hs ss[p] (Array.getElem_mem_toList hp)
      have h2 : (ss.map fun t => k.at t.1 t.2).getD p 0 = k.at ss[p].1 ss[p].2 := by
        simp [Array.getD_eq_getD_getElem?, hp]
      rw [h2, h.at_eq (by omega), hn]
      exact (F_lt h1.2 (show ss[p].1 < i + 1 by omega)).trans_le (by omega)
    · dsimp only
      rw [hlane r o ho, hn, Z_at hj]
      split_ifs with hx
      · subst hx
        simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_nil,
          Option.getD_none, Int.cast_zero, zero_mul, sum_const_zero, add_zero, le_refl]
      · have h1 := hbox o (mkRat x (2 ^ formBits)) hS
        have h2 := planeOf_le hS (by omega : i < ops.size) (hO i (by omega)).2
          ((laneOf ops o).given.getD i #[]) j (mkRat x (2 ^ formBits))
        rw [← laneOf_get o (by omega : i < ops.size)] at h2
        have h3 := spread_le h (by omega : i < ops.size + 1) hs
          (slotAt (ops.getD i default) j) h1 h2
        rw [← mul_assoc, mul_comm ((2 : ℝ) ^ formBits), real_eq] at h3
        exact h3

/-- **What a claim checked at a leaf says** of a run that breaks every claim of `any`. -/
def Valid (Q : Query) (vals : Array (Array ℝ)) (o : Obl) : Prop :=
  match o.claim with
  | some c => dotR (Q.claims.getD c ([], 0)).1 (node vals Q.ops.size) ≤ (Q.claims.getD c ([], 0)).2
  | none => False

variable {Q : Query}

lemma valid_of_oblOk {ar : Arith} (hR : Run ar Q.ops vals)
    (hV : ∀ v ∈ Q.any, ¬ GraphProof.Holds v (node vals 0) (node vals Q.ops.size)) {o : Obl}
    (hS : Good Q.ops o.st vals) (h : oblOk Q (tabOf Q.ops) o = true) : Valid Q vals o := by
  obtain ⟨st, c, L⟩ := o
  cases c with
  | some c => exact oblOk_claim hR hS h
  | none => exact oblOk_any hR hS h hV

/-- The terms of a claim on a node. -/
lemma top_sum (s : ℕ) : ∀ (c : List ℚ) (n : ℕ), (((c.zipIdx n).map fun p : ℚ × ℕ =>
      ((s, p.2, -p.1) : ℕ × ℕ × ℚ)).map fun t => (t.2.2 : ℝ) * at0 (node vals t.1) t.2.1).sum =
    -rowL n c (node vals s)
  | [], _ => by simp [rowL]
  | a :: c, n => by
    rw [List.zipIdx_cons, List.map_cons, List.map_cons, List.sum_cons, top_sum s c (n + 1), rowL]
    push_cast; ring

/-- **A lower bound of the form of a claim proves the claim.** -/
lemma valid_of_goal (hV : ∀ v ∈ Q.any, ¬ GraphProof.Holds v (node vals 0) (node vals Q.ops.size))
    {o : Obl} {v : ℤ} (hv : (v : ℝ) ≤ 2 ^ formBits * planeV vals (goalPlane Q o))
    (h : goalOk o v = true) : Valid Q vals o := by
  have hp : (0 : ℝ) < 2 ^ formBits := by positivity
  obtain ⟨st, c, L⟩ := o
  cases c with
  | some c =>
    simp only [goalOk, decide_eq_true_eq] at h
    have h0 : (0 : ℝ) ≤ planeV vals (goalPlane Q ⟨st, some c, L⟩) := by
      have : (0 : ℝ) ≤ v := by exact_mod_cast h
      exact nonneg_of_mul_nonneg_right (this.trans hv) hp
    simp only [goalPlane, planeV, top_sum] at h0
    simp only [Valid, dotR]
    linarith
  | none =>
    simp only [goalOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    have h0 : (0 : ℝ) < planeV vals (goalPlane Q ⟨st, none, L⟩) := by
      have : (0 : ℝ) < v := by exact_mod_cast h.2
      exact (mul_pos_iff_of_pos_left hp).1 (this.trans_le hv)
    refine all_broken h.1 hV (le_of_eq ?_) (Or.inl h0)
    rw [← combo_eq]
    simp only [goalPlane, planeV, List.map_append, List.sum_append, top_sum, dotR]
    ring

lemma stepAt_ok (hO : OpOk ops vals) (h : KOk ops vals (ops.size + 1) k) (os : List Obl)
    (ms : Array (Option (ℕ × ℕ))) {n : ℕ} (hn : n < k.cells.size) :
    (stepAt ops k (os.map (laneOf ops)).toArray ms n).Wf n ∧
      ∀ r o, os[r]? = some o → Good ops o.st vals →
        (stepAt ops k (os.map (laneOf ops)).toArray ms n).Ok n (Z vals) r := by
  have hq : Both vals n (k.cells.getD n default) := ⟨h.wf n hn, h.ok n hn⟩
  clear hn
  unfold stepAt
  dsimp only
  generalize k.cells.getD n default = q at hq ⊢
  split
  · exact ⟨hq.1, fun _ _ _ _ => hq.2⟩
  · next i j _ =>
    split_ifs with hc
    · obtain ⟨h1, h2, h3⟩ := hc
      subst h1
      exact ownStep_ok hO h h2 ((h.sizeB i) ▸ h3) hq
    · exact ⟨hq.1, fun _ _ _ _ => hq.2⟩

/-- **Claims checked together are true** where their states are. -/
lemma together_ok {ar : Arith} (hR : Run ar Q.ops vals)
    (hV : ∀ v ∈ Q.any, ¬ GraphProof.Holds v (node vals 0) (node vals Q.ops.size))
    (h : KOk Q.ops vals (Q.ops.size + 1) k) {ts : List Todo}
    (ht : together Q (tabOf Q.ops) k ts = true) :
    ∀ t ∈ ts, Good Q.ops t.o.st vals → Valid Q vals t.o := by
  have slow : (ts.all fun t => oblOk Q (tabOf Q.ops) t.o) = true →
      ∀ t ∈ ts, Good Q.ops t.o.st vals → Valid Q vals t.o := fun hs t ht' hS =>
    valid_of_oblOk hR hV hS (List.all_eq_true.1 hs t ht')
  unfold together at ht
  dsimp only at ht
  split_ifs at ht with hr
  swap
  · exact slow ht
  split at ht
  · exact slow ht
  · next vs hv =>
    intro t ht' hS
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht'
    rw [List.all_map, List.all_eq_true] at hr
    have hform := (intPlane_le h (Nat.lt_succ_self _) formBits (hr _ ht')).2
    have ho : (ts.map (·.o))[i]? = some ts[i].o := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some]
    have hf : ((ts.map fun t => goalPlane Q t.o).map (intPlane formBits k))[i]? =
        some (intPlane formBits k (goalPlane Q ts[i].o)) := by
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
        Option.map_some]
    have hst := fun n hn => stepAt_ok (opOk_of_run hR) h (ts.map (·.o)) (marks Q.ops k ts)
      (n := n) hn
    generalize intPlane formBits k (goalPlane Q ts[i].o) = f at hform hf
    generalize stepAt Q.ops k _ _ = step at hv hst
    obtain ⟨hl, hle⟩ := Sweep.run_le (z := Z vals) (fun n hn => (hst n hn).1) hv
    have hiv : i < vs.length := by rw [hl]; simpa using hi
    have h1 := hle i f hf fun n hn => (hst n hn).2 i ts[i].o ho hS
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiv, Option.getD_some] at h1
    have hiz : i < (ts.zip vs).length := by rw [List.length_zip]; omega
    have h2 := List.all_eq_true.1 ht _ (List.getElem_mem hiz)
    rw [List.getElem_zip, Bool.or_eq_true] at h2
    rcases h2 with h2 | h2
    · refine valid_of_goal hV (h1.trans ?_) h2
      linarith
    · exact valid_of_oblOk hR hV hS h2

lemma todoOk_ok {ar : Arith} (hR : Run ar Q.ops vals)
    (hV : ∀ v ∈ Q.any, ¬ GraphProof.Holds v (node vals 0) (node vals Q.ops.size))
    (h : KOk Q.ops vals (Q.ops.size + 1) k) {ts : List Todo}
    (ht : todoOk Q (tabOf Q.ops) k ts = true) :
    ∀ t ∈ ts, Good Q.ops t.o.st vals → Valid Q vals t.o := by
  intro t ht'
  unfold todoOk at ht
  rw [Par.map_eq, List.all_map, List.all_eq_true] at ht
  rw [← Par.flatten_chunks Sweep.together ts, List.mem_flatten] at ht'
  obtain ⟨ch, hch, htc⟩ := ht'
  exact together_ok hR hV h (ht ch hch) t htc

/-! ### The tree -/

lemma mem_todo_acc {ar : Arith} : ∀ (t : Tree) (st : State) (cuts : List (ℕ × ℕ))
    (acc : List Todo), ∀ x ∈ acc, x ∈ todo ar Q t st cuts acc
  | .leaf ls, st, cuts, acc, x, hx => by rw [todo]; exact List.mem_append_right _ hx
  | .split i j v t0 t1, st, cuts, acc, x, hx => by
    rw [todo]; exact mem_todo_acc t0 _ _ _ x (mem_todo_acc t1 _ _ _ x hx)
  | .ranges _ _, st, cuts, acc, x, hx => by rw [todo]; exact hx

/-- On several cores, the same answer. -/
lemma allParts_eq {ar : Arith} {tab : Array IRows} {frows : Array (Array FRow)} {retry : Bool}
    (t : Tree) (st : State) :
    allParts ar Q tab frows retry t st = partsOk ar Q tab frows retry t st := by
  unfold allParts
  rw [Par.map_eq, List.all_map]
  induction t generalizing st with
  | leaf ls => simp [parts]
  | ranges t sl _ => simp [parts]
  | split i j v t0 t1 h0 h1 => rw [parts, partsOk, List.all_append, h0, h1]

/-- What the claims of a tree say together. -/
def Proved (Q : Query) (vals : Array (Array ℝ)) : Prop :=
  Q.any = [] ∧ ∀ k < Q.claims.length,
    dotR (Q.claims.getD k ([], 0)).1 (node vals Q.ops.size) ≤ (Q.claims.getD k ([], 0)).2

/-- **A tree whose leaves and parts pass proves the claims.** -/
theorem tree_ok {ar : Arith} (hR : Run ar Q.ops vals)
    (hV : ∀ v ∈ Q.any, ¬ GraphProof.Holds v (node vals 0) (node vals Q.ops.size)) :
    ∀ (t : Tree) (st : State) (cuts : List (ℕ × ℕ)) (acc : List Todo) (retry : Bool),
      Good Q.ops st vals →
      (∀ x ∈ todo ar Q t st cuts acc, Good Q.ops x.o.st vals → Valid Q vals x.o) →
      partsOk ar Q (tabOf Q.ops) (frowsOf Q.ops) retry t st = true → Proved Q vals
  | .leaf ls, st, cuts, acc, _, hS, hx, _ => by
    rw [todo, GraphProof.obls] at hx
    split_ifs at hx with ha
    · refine ⟨List.isEmpty_iff.1 ha, fun c hc => ?_⟩
      exact hx ⟨⟨st, some c, ls.getD c {}⟩, cuts⟩ (List.mem_append_left _ (List.mem_map.2
        ⟨_, List.mem_map.2 ⟨c, List.mem_range.2 hc, rfl⟩, rfl⟩)) hS
    · exact (hx ⟨⟨st, none, ls.getD 0 {}⟩, cuts⟩ (by simp) hS).elim
  | .split i j v t0 t1, st, cuts, acc, retry, hS, hx, hp => by
    rw [partsOk, Bool.and_eq_true] at hp
    rw [todo] at hx
    have hb := (hS.box i).2.2 j
    rcases le_total (at0 (node vals i) j) (v : ℝ) with hv | hv
    · exact tree_ok hR hV t0 _ _ _ retry (cutAt_inv hR hS ⟨hb.1, hv⟩) hx hp.1
    · exact tree_ok hR hV t1 _ _ _ retry (cutAt_inv hR hS ⟨hv, hb.2⟩)
        (fun x h => hx x (mem_todo_acc t0 _ _ _ x h)) hp.2
  | .ranges t sl, st, _, _, retry, hS, _, hp => by
    rw [partsOk] at hp
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hp
    have hk := rangesFast_ok hR sl hS
    rcases hp with ⟨h1, h2⟩ | ⟨-, h2⟩
    · exact tree_ok hR hV t _ [] [] false hk.st (todoOk_ok hR hV hk h1) h2
    · rw [Par.all_eq, List.all_eq_true] at h2
      exact obls_sound hR hV (.ranges t sl) st hS h2

lemma treeOk_ok {ar : Arith} (hR : Run ar Q.ops vals)
    (hV : ∀ v ∈ Q.any, ¬ GraphProof.Holds v (node vals 0) (node vals Q.ops.size)) {t : Tree}
    {st : State} (hS : Good Q.ops st vals)
    (h : treeOk ar Q (tabOf Q.ops) (frowsOf Q.ops) st t = true) : Proved Q vals := by
  unfold treeOk at h
  rw [allParts_eq, Bool.and_eq_true] at h
  refine tree_ok hR hV t st [] [] true hS (fun x hx => ?_) h.2
  have h1 := h.1
  split at h1
  · next he => rw [he] at hx; simp at hx
  · exact todoOk_ok hR hV (knownOf_ok (opOk_of_run hR) hS) h1 x hx

/-- **What a passing check says of a run**, exact or not, from an input of the box, if its input and
its output break every claim of `any`. -/
theorem checkWith_sound {ar : Arith} {t : Tree} (h : checkWith ar Q t = true)
    (hR : Run ar Q.ops vals) (hs : vals.size ≤ Q.ops.size + 1)
    (hx : BoxA Q.lo Q.hi (node vals 0))
    (hV : ∀ v ∈ Q.any, ¬ GraphProof.Holds v (node vals 0) (node vals Q.ops.size)) :
    Q.any = [] ∧ ∀ k < Q.claims.length,
      dotR (Q.claims.getD k ([], 0)).1 (node vals Q.ops.size) ≤ (Q.claims.getD k ([], 0)).2 := by
  unfold checkWith at h
  dsimp only at h
  cases hf : forward ar Q.ops (tabOf Q.ops) Q.lo Q.hi Q.ops.size with
  | none => simp [hf] at h
  | some s =>
    simp only [hf, Bool.and_eq_true] at h
    exact treeOk_ok hR hV (forward_good hR hs hx hf h.1.2) h.2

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
    (hV : ∀ v ∈ Q.any, ¬ GraphProof.Holds v x (gEval Q.ops.toList x)) :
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
    (hx : BoxA Q.lo Q.hi x) : ∃ v ∈ Q.any, GraphProof.Holds v x (gEval Q.ops.toList x) := by
  by_contra hV
  push Not at hV
  exact ha (check_sound h hx hV).1

/-! ### Nothing is refused for the speed -/

lemma todoOk_of_obls {tab : Array IRows} {ts : List Todo}
    (h : ∀ t ∈ ts, oblOk Q tab t.o = true) : todoOk Q tab k ts = true := by
  unfold todoOk
  rw [Par.map_eq, List.all_map, List.all_eq_true]
  intro ch hch
  have hc : ∀ t ∈ ch, oblOk Q tab t.o = true := fun t ht => h t (by
    rw [← Par.flatten_chunks Sweep.together ts]; exact List.mem_flatten.2 ⟨ch, hch, ht⟩)
  have slow : (ch.all fun t => oblOk Q tab t.o) = true := List.all_eq_true.2 hc
  simp only [Function.comp_apply, id_eq, together]
  split_ifs
  · split
    · exact slow
    · refine List.all_eq_true.2 fun p hp => ?_
      rw [hc p.1 (List.of_mem_zip (show (p.1, p.2) ∈ _ from hp)).1, Bool.or_true]
  · exact slow

lemma tree_of_obls {ar : Arith} {tab : Array IRows} {frows : Array (Array FRow)} :
    ∀ (t : Tree) (st : State) (cuts : List (ℕ × ℕ)) (acc : List Todo),
      (∀ o ∈ GraphProof.obls ar Q tab st t, oblOk Q tab o = true) →
      (∀ x ∈ acc, oblOk Q tab x.o = true) →
        (∀ x ∈ todo ar Q t st cuts acc, oblOk Q tab x.o = true) ∧
          partsOk ar Q tab frows true t st = true
  | .leaf ls, st, cuts, acc, h, ha => by
    refine ⟨fun x hx => ?_, rfl⟩
    rw [todo] at hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
      exact h o ho
    · exact ha x hx
  | .split i j v t0 t1, st, cuts, acc, h, ha => by
    rw [GraphProof.obls] at h
    obtain ⟨a1, a2⟩ := tree_of_obls (frows := frows) t1 _ ((i, j) :: cuts) acc
      (fun o ho => h o (List.mem_append_right _ ho)) ha
    obtain ⟨b1, b2⟩ := tree_of_obls (frows := frows) t0 _ ((i, j) :: cuts) _
      (fun o ho => h o (List.mem_append_left _ ho)) a1
    refine ⟨by rw [todo]; exact b1, ?_⟩
    rw [partsOk, Bool.and_eq_true]
    exact ⟨b2, a2⟩
  | .ranges t sl, st, cuts, acc, h, ha => by
    refine ⟨by rw [todo]; exact ha, ?_⟩
    rw [partsOk]
    simp only [Bool.or_eq_true, Bool.and_eq_true]
    exact Or.inr ⟨trivial, by rw [Par.all_eq, List.all_eq_true]; exact h⟩

/-- A tree whose leaves all pass one by one passes. -/
lemma treeOk_of_obls {ar : Arith} {tab : Array IRows} {frows : Array (Array FRow)} {st : State}
    {t : Tree} (h : ∀ o ∈ GraphProof.obls ar Q tab st t, oblOk Q tab o = true) :
    treeOk ar Q tab frows st t = true := by
  obtain ⟨h1, h2⟩ := tree_of_obls (frows := frows) t st [] [] h (by simp)
  unfold treeOk
  rw [allParts_eq, h2, Bool.and_true]
  split
  · rfl
  · exact todoOk_of_obls h1

/-- **Every proof that the check with one bound at a time accepts passes.** -/
theorem checkWith_of_checkWith {ar : Arith} {t : Tree} (h : GraphProof.checkWith ar Q t = true) :
    checkWith ar Q t = true := by
  unfold GraphProof.checkWith at h
  unfold checkWith
  dsimp only at h ⊢
  cases hf : forward ar Q.ops (tabOf Q.ops) Q.lo Q.hi Q.ops.size with
  | none => simp [hf] at h
  | some s =>
    simp only [hf, Bool.and_eq_true, Par.all_eq, Par.map_eq, List.all_map, List.all_eq_true,
      Function.comp_apply, id_eq] at h ⊢
    refine ⟨h.1, treeOk_of_obls fun o ho => ?_⟩
    obtain ⟨p, hp, ho'⟩ := mem_obls_parts t s o ho
    exact h.2 p hp o ho'

/-- **Every proof that `GraphProof.check` accepts passes.** -/
theorem check_of_check {t : Tree} (h : GraphProof.check Q t = true) : check Q t = true :=
  checkWith_of_checkWith h

end GraphFast

end NeuralNet

end Englib
