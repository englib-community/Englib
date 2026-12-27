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

Two networks that are nearly the same may stand side by side in one graph. Then a node may have a
twin (`Twins`): the difference of the two gets entries of its own, bounded from the difference of
the nodes before it, and the node is its twin plus the difference. In a claim on the difference of
the outputs the twin cancels.

The rounding makes the bounds weaker, by about `2^(−fracBits)` of the numbers. A claim that they do
not prove is checked again by `GraphProof`, so the check accepts every proof that
`GraphProof.checkWith` accepts.

## Main definitions

* `GraphFast.planeV`: the value of a plane.
* `GraphFast.Z`: the entries of all nodes, and of the differences from twins, in one line.
* `GraphFast.KOk`: what the checker knows is true of a run.

## Main statements

* `GraphFast.planeOf_le`: **the plane of an entry is below its multiple**, for every operation.
* `GraphFast.lessCells_ok`: the forms around the difference of a node from its twin hold.
* `GraphFast.rangesFast_ok`: the boxes found hold the values of the nodes.
* `GraphFast.checkWith_sound`, `GraphFast.sound_all`, `GraphFast.sound_any`: **if the check passes,
  every real input of the box meets the claims**.
* `GraphFast.jobsOk_sound`: the same for several queries on one box, checked together.
* `GraphFast.check_of_check`, `GraphFast.jobsOk_of_check`: every proof that `GraphProof.check`
  accepts passes.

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

variable {ops : Array GOp} {vals : Array (Array ℝ)} {T : Twins}

lemma node_getD (i : ℕ) : vals.getD i #[] = node vals i := rfl

lemma node_out {i : ℕ} (h : vals.size ≤ i) : node vals i = #[] := by
  simp [node, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h]

/-- `Twins.at` for the values of the nodes. -/
def atV (T : Twins) (vals : Array (Array ℝ)) (i : ℕ) : Option ℕ :=
  match T.of.getD i none with
  | none => none
  | some s => if s < i ∧ (node vals s).size = (node vals i).size then some s else none

lemma at_eq_atV {bs : Boxes} (h : GraphProof.Inv bs vals) (i : ℕ) : T.at bs i = atV T vals i := by
  unfold Twins.at atV
  cases T.of.getD i none with
  | none => rfl
  | some s => dsimp only; rw [(h s).1, (h i).1]

lemma atV_some {i s : ℕ} (h : atV T vals i = some s) :
    s < i ∧ (node vals s).size = (node vals i).size := by
  unfold atV at h
  split at h
  · exact absurd h (by simp)
  · split_ifs at h with hc
    obtain rfl := Option.some.inj h
    exact hc

/-- The entries of a node, after those of its difference from its twin if it has one. -/
def block (T : Twins) (vals : Array (Array ℝ)) (i : ℕ) : Array ℝ :=
  match atV T vals i with
  | none => node vals i
  | some s => Array.zipWith (· - ·) (node vals i) (node vals s) ++ node vals i

/-- How many entries the difference has. -/
def dsz (T : Twins) (vals : Array (Array ℝ)) (i : ℕ) : ℕ :=
  match atV T vals i with
  | none => 0
  | some _ => (node vals i).size

lemma block_size (i : ℕ) : (block T vals i).size = dsz T vals i + (node vals i).size := by
  unfold block dsz
  cases h : atV T vals i with
  | none => simp
  | some s => simp [(atV_some h).2]

/-- All the blocks. -/
def blocks (T : Twins) (vals : Array (Array ℝ)) : List (Array ℝ) :=
  (List.range vals.size).map (block T vals)

lemma blocks_getD (i : ℕ) : (blocks T vals).getD i #[] = block T vals i := by
  unfold blocks
  by_cases h : i < vals.size
  · simp [List.getD_eq_getElem?_getD, h]
  · have : block T vals i = #[] := by
      have h1 := block_size (T := T) (vals := vals) i
      have h2 : dsz T vals i = 0 := by
        unfold dsz; split
        · rfl
        · rw [node_out (by omega)]; rfl
      rw [h2, node_out (by omega)] at h1
      exact Array.eq_empty_of_size_eq_zero (by simpa using h1)
    rw [this]
    simp [List.getD_eq_getElem?_getD, h]

/-- The entries of all the nodes, and of the differences, in one line. -/
noncomputable def Z (T : Twins) (vals : Array (Array ℝ)) : ℕ → ℝ := lineV (blocks T vals)

/-- The number of the first entry of the difference of node `i`. -/
def D (T : Twins) (vals : Array (Array ℝ)) (i : ℕ) : ℕ := firstOf (blocks T vals) i

/-- The number of the first entry of node `i`. -/
def F (T : Twins) (vals : Array (Array ℝ)) (i : ℕ) : ℕ := D T vals i + dsz T vals i

lemma D_succ (i : ℕ) : D T vals (i + 1) = F T vals i + (node vals i).size := by
  rw [D, firstOf_succ, blocks_getD, block_size, F, D]; omega

lemma D_mono {i k : ℕ} (h : i ≤ k) : D T vals i ≤ D T vals k := by
  induction k with
  | zero => rw [Nat.le_zero.1 h]
  | succ k ih =>
    rcases Nat.lt_or_ge i (k + 1) with h1 | h1
    · exact (ih (by omega)).trans (by rw [D_succ, F]; omega)
    · rw [show i = k + 1 by omega]

lemma Z_node {i j : ℕ} (hj : j < (node vals i).size) :
    Z T vals (F T vals i + j) = at0 (node vals i) j := by
  have h1 := lineV_at (blocks T vals) i (dsz T vals i + j)
    (by rw [blocks_getD, block_size]; omega)
  rw [blocks_getD, ← Nat.add_assoc] at h1
  refine h1.trans ?_
  unfold block dsz
  cases h : atV T vals i with
  | none => simp
  | some s =>
    have h2 := (atV_some h).2
    simp [at0, Array.getD_eq_getD_getElem?, Array.getElem?_append, h2]

lemma Z_dif {i j s : ℕ} (hs : atV T vals i = some s) (hj : j < (node vals i).size) :
    Z T vals (D T vals i + j) = at0 (node vals i) j - at0 (node vals s) j := by
  have h1 := lineV_at (blocks T vals) i j (by rw [blocks_getD, block_size]; omega)
  rw [blocks_getD] at h1
  refine h1.trans ?_
  have h2 := (atV_some hs).2
  unfold block
  rw [hs]
  have h3 : at0 (Array.zipWith (· - ·) (node vals i) (node vals s) ++ node vals i) j =
      at0 (Array.zipWith (· - ·) (node vals i) (node vals s)) j := by
    simp [at0, Array.getD_eq_getD_getElem?, Array.getElem?_append, h2, hj]
  dsimp only
  rw [h3, at0_zipWith', ite_eq_left ⟨hj, by omega⟩]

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
  · simp only [boxCell, Sweep.terms_empty, List.toList_toArray, dotZ_nil]; linarith
  · simp only [boxCell, Sweep.terms_empty, List.toList_toArray, dotZ_nil, Bool.false_eq_true,
      ite_false]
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
  have hlo : (sumCell js e l).lo.terms.toList =
      js.toList.map fun j => (j, (2 ^ fracBits : ℤ)) := by
    simp only [sumCell, Sweep.terms_of, Array.toList_map]
  have hd : dotZ z 0 (sumCell js e l).lo.terms.toList = 2 ^ fracBits * (js.toList.map z).sum := by
    rw [hlo, (same_terms _ _ z).1]; push_cast; rfl
  have ha : absRow (sumCell js e l).lo.terms = (sumCell js e l).abs := by
    rw [Sweep.absRow_eq, hlo, (same_terms _ _ z).2, Int.natAbs_pow]
    rfl
  obtain ⟨h2, h3⟩ := abs_le.1 h
  have hp : (0 : ℝ) < 2 ^ fracBits := by positivity
  refine ⟨⟨fun p hp => ?_, fun h => absurd h (by simp [sumCell]), ha.le,
    fun h => absurd h (by simp [sumCell])⟩, ⟨?_, ?_, below_ok hl⟩⟩
  · rw [hlo, List.mem_map] at hp
    simp only [sumCell]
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

/-- The difference of two nodes. -/
noncomputable def dif (vals : Array (Array ℝ)) (i s : ℕ) : Array ℝ :=
  Array.zipWith (· - ·) (node vals i) (node vals s)

lemma dif_at {i s : ℕ} (h : (node vals s).size = (node vals i).size) (j : ℕ) :
    at0 (dif vals i s) j = at0 (node vals i) j - at0 (node vals s) j := by
  unfold dif
  rw [at0_zipWith']
  split_ifs with hj
  · rfl
  · rw [at0_out (x := node vals i) (by omega), at0_out (x := node vals s) (by omega), sub_zero]

/-- The difference of a node from its twin, empty if it has none. -/
noncomputable def dval (T : Twins) (vals : Array (Array ℝ)) (i : ℕ) : Array ℝ :=
  match atV T vals i with
  | none => #[]
  | some s => dif vals i s

/-- The differences of the first `M` nodes. -/
noncomputable def dvals (T : Twins) (vals : Array (Array ℝ)) (M : ℕ) : Array (Array ℝ) :=
  (Array.range M).map (dval T vals)

lemma dvals_node {M i : ℕ} (h : i < M) : node (dvals T vals M) i = dval T vals i := by
  simp [node, dvals, Array.getD_eq_getD_getElem?, h]

lemma dvals_push {M : ℕ} {bs : Boxes} {b : Array ℚ × Array ℚ} (hs : bs.size = M)
    (h : GraphProof.Inv bs (dvals T vals M)) (hb : BoxA b.1 b.2 (dval T vals M)) :
    GraphProof.Inv (bs.push b) (dvals T vals (M + 1)) := by
  intro i
  rw [nodeB_push, hs]
  split_ifs with hi
  · subst hi; rw [dvals_node (Nat.lt_succ_self _)]; exact hb
  · have := h i
    rcases Nat.lt_or_ge i M with h1 | h1
    · rw [dvals_node h1] at this; rwa [dvals_node (by omega)]
    · have e : ∀ N ≤ i, node (dvals T vals N) i = #[] := fun N hN => node_out (by simpa [dvals])
      rw [e _ h1] at this; rwa [e _ (by omega)]

/-- **What the checker knows of a run is true**: the state, and for the first `m` nodes, with the
difference of the next one from its twin if `d` is 1, the numbers, the cells and the lower ends of
the entries. -/
structure KOk (T : Twins) (ops : Array GOp) (vals : Array (Array ℝ)) (m d : ℕ) (k : Known) :
    Prop where
  /-- The state. -/
  st : Good ops k.st vals
  /-- The numbers of the first entries. -/
  off : ∀ i < m, k.off.getD i 0 = F T vals i
  /-- How many there are. -/
  offS : k.off.size = m
  /-- The numbers of the first entries of the differences. -/
  doff : ∀ i < m + d, k.doff.getD i 0 = D T vals i
  /-- How many there are. -/
  doffS : k.doff.size = m + d
  /-- The boxes of the differences. -/
  dbox : GraphProof.Inv k.dbox (dvals T vals (m + d))
  /-- How many there are. -/
  dboxS : k.dbox.size = m + d
  /-- A cell for each entry. -/
  size : k.cells.size = if d = 0 then D T vals m else F T vals m
  /-- The cells read earlier entries. -/
  wf : ∀ n < k.cells.size, (k.cells.getD n default).Wf n
  /-- The cells hold. -/
  ok : ∀ n < k.cells.size, (k.cells.getD n default).Ok n (Z T vals)
  /-- A lower end for each entry. -/
  loS : k.lo.size = k.cells.size
  /-- The lower ends hold. -/
  lo : ∀ n < k.cells.size, ((at0 k.lo n : ℚ) : ℝ) ≤ Z T vals n

variable {k : Known} {m d i : ℕ}

lemma KOk.size_ge (h : KOk T ops vals m d k) : D T vals m ≤ k.cells.size := by
  rw [h.size]; split_ifs
  · exact le_rfl
  · unfold F; omega

/-- An entry of a node has a number, and its value there. -/
lemma KOk.at_ok (h : KOk T ops vals m d k) {s j : ℕ} (hs : s < m) (hj : j < (node vals s).size) :
    k.at s j < k.cells.size ∧ Z T vals (k.at s j) = at0 (node vals s) j := by
  rw [Known.at, h.off s hs]
  refine ⟨?_, Z_node hj⟩
  have h1 := D_succ (T := T) (vals := vals) s
  have h2 := D_mono (T := T) (vals := vals) (show s + 1 ≤ m by omega)
  have h3 := h.size_ge
  omega

/-- The entries of a node come before those of the next ones. -/
lemma KOk.at_lt (h : KOk T ops vals m d k) {s r j t : ℕ} (hsr : s < r) (hr : r < m)
    (hj : j < (node vals s).size) : k.at s j < k.at r t := by
  rw [Known.at, Known.at, h.off s (by omega), h.off r hr]
  have h1 := D_succ (T := T) (vals := vals) s
  have h2 := D_mono (T := T) (vals := vals) (show s + 1 ≤ r by omega)
  have h3 : F T vals r = D T vals r + dsz T vals r := rfl
  omega

/-- So has an entry of a difference. -/
lemma KOk.dat_ok (h : KOk T ops vals m d k) {s r j : ℕ} (hs : s < m + d) (hd : d ≤ 1)
    (hr : atV T vals s = some r) (hj : j < (node vals s).size) :
    k.dat s j < k.cells.size ∧
      Z T vals (k.dat s j) = at0 (node vals s) j - at0 (node vals r) j := by
  rw [Known.dat, h.doff s hs]
  refine ⟨?_, Z_dif hr hj⟩
  have h0 : F T vals s = D T vals s + (node vals s).size := by simp [F, dsz, hr]
  by_cases hsm : s < m
  · have h1 := D_succ (T := T) (vals := vals) s
    have h2 := D_mono (T := T) (vals := vals) (show s + 1 ≤ m by omega)
    have h3 := h.size_ge
    omega
  · obtain rfl : s = m := by omega
    rw [h.size, ite_eq_right (by omega), h0]
    omega

lemma KOk.sizeB (h : KOk T ops vals m d k) (s : ℕ) :
    (nodeB k.st.bs s).1.size = (node vals s).size := (h.st.box s).1

lemma KOk.atB (h : KOk T ops vals m d k) (s : ℕ) : T.at k.st.bs s = atV T vals s :=
  at_eq_atV h.st.box s

/-- **A plane in integers is below it**, for any numbers `ix` of its entries and their values `w`
there. -/
lemma intPlane_le {N : ℕ} {lo : Array ℚ} (hlo : ∀ n < N, ((at0 lo n : ℚ) : ℝ) ≤ z n) (b : ℕ)
    {ix : ℕ → ℕ → ℕ} {w : ℕ → ℕ → ℝ} {p : Plane}
    (hp : ∀ t ∈ p.1, ix t.1 t.2.1 < N ∧ z (ix t.1 t.2.1) = w t.1 t.2.1) :
    (∀ t ∈ (intPlane b ix lo p).1.toList, t.1 < N) ∧
      dotZ z 0 (intPlane b ix lo p).1.toList + ((intPlane b ix lo p).2 : ℤ) ≤
        2 ^ b * ((p.1.map fun t => (t.2.2 : ℝ) * w t.1 t.2.1).sum + p.2) := by
  obtain ⟨ts, c⟩ := p
  dsimp only at hp
  have hc := dn_le b c
  have key : ((ts.map fun t => (((dn b t.2.2 : ℤ) : ℝ) * z (0 + ix t.1 t.2.1))).sum +
        (((ts.map fun t => cost b t.2.2 (at0 lo (ix t.1 t.2.1))).sum : ℤ) : ℝ) ≤
          2 ^ b * (ts.map fun t => (t.2.2 : ℝ) * w t.1 t.2.1).sum) := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      obtain ⟨h1, h2⟩ := hp t (by simp)
      have i2 := ih fun t' ht' => hp t' (by simp [ht'])
      have h4 := cost_le (b := b) (q := t.2.2) (hlo _ h1)
      simp only [List.map_cons, List.sum_cons, Int.cast_add]
      rw [Nat.zero_add, ← h2]
      nlinarith
  refine ⟨fun t ht => ?_, ?_⟩
  · simp only [intPlane, List.mem_map] at ht
    obtain ⟨t, ht, rfl⟩ := ht
    exact (hp t ht).1
  · simp only [intPlane, dotZ, List.map_map, Int.cast_add]
    simp only [Function.comp_def]
    push_cast at key ⊢
    linarith

/-- The entries that a plane reads exist. -/
lemma reads_ok (h : KOk T ops vals m d k) (hi : i < m) {p : Plane}
    (hp : readsOk k.st.bs i p = true) :
    ∀ t ∈ p.1, k.at t.1 t.2.1 < k.cells.size ∧ Z T vals (k.at t.1 t.2.1) =
      at0 (node vals t.1) t.2.1 := by
  simp only [readsOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
  intro t ht
  obtain ⟨h1, h2⟩ := hp t ht
  rw [h.sizeB] at h2
  exact h.at_ok (by omega) h2

/-- **An entry between two planes.** -/
lemma planeCell_ok (h : KOk T ops vals m d k) (hi : i < m) {l u : ℚ} {p q : Plane}
    (hn : k.cells.size ≤ n) (hb : (l : ℝ) ≤ Z T vals n ∧ Z T vals n ≤ u)
    (hp : planeV vals p ≤ Z T vals n) (hq : planeV vals q ≤ -Z T vals n) :
    (planeCell k i l u p q).Wf n ∧ (planeCell k i l u p q).Ok n (Z T vals) := by
  unfold planeCell
  split_ifs with hr
  · rw [Bool.and_eq_true] at hr
    obtain ⟨a1, a2⟩ := intPlane_le h.lo fracBits (ix := k.at)
      (w := fun s j => at0 (node vals s) j) (reads_ok h hi hr.1)
    obtain ⟨b1, b2⟩ := intPlane_le h.lo fracBits (ix := k.at)
      (w := fun s j => at0 (node vals s) j) (reads_ok h hi hr.2)
    have hw : (0 : ℝ) ≤ 2 ^ fracBits := by positivity
    have c1 := mul_le_mul_of_nonneg_left hp hw
    have c2 := mul_le_mul_of_nonneg_left hq hw
    unfold planeV at c1 c2
    refine ⟨⟨fun t ht => ?_, fun _ t ht => ?_, by simp, by simp⟩, ⟨?_, ?_, below_ok hb.1⟩⟩
    · have := a1 t (by simpa using ht); dsimp only; omega
    · have := b1 t (by simpa using ht); dsimp only; omega
    · dsimp only; rw [Sweep.terms_of]; linarith
    · simp only [Bool.false_eq_true, ite_false, Sweep.terms_of]; linarith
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

lemma relu_leaky_one (t : ℝ) : max 0 t = leakyRR 0 t := by
  unfold leakyRR
  split_ifs with ht
  · exact max_eq_right ht
  · simp [max_eq_left (not_le.1 ht).le]

lemma at0_mapIdx (x : Array ℚ) (f : ℕ → ℚ → ℚ) {j : ℕ} (h : j < x.size) :
    at0 (x.mapIdx f) j = f j (at0 x j) := by
  simp [at0, Array.getD_eq_getD_getElem?, h]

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
def Both (z : ℕ → ℝ) (n : ℕ) (c : Cell) : Prop := c.Wf n ∧ c.Ok n z

/-- `m` cells for the entries from number `n`, which hold. -/
def NodeOk (z : ℕ → ℝ) (n m : ℕ) (cs : Array Cell) : Prop :=
  cs.size = m ∧ ∀ j < m, Both z (n + j) (cs.getD j default)

lemma entries_ok {m : ℕ} {c : ℕ → Cell} (h : ∀ j < m, Both z (n + j) (c j)) :
    NodeOk z n m ((Array.range m).map c) := by
  refine ⟨by simp, fun j hj => ?_⟩
  have : ((Array.range m).map c).getD j default = c j := by
    simp [Array.getD_eq_getD_getElem?, hj]
  rw [this]
  exact h j hj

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

/-- One division gives both the weight rounded down and whether it is exact. -/
lemma roundOf_eq (k : ℕ) (w : ℚ) : roundOf k w =
    (Sweep.encode (dn k w), if exactQ k w then 0 else 1) := by
  have hd : 0 < w.den := w.den_pos
  unfold roundOf dn exactQ Sweep.encode
  dsimp only
  generalize w.den = d at hd
  generalize w.num = m
  have hdz : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have h1 := Nat.div_add_mod (m.natAbs * 2 ^ k) d
  have h2 := Nat.mod_lt (m.natAbs * 2 ^ k) hd
  generalize m.natAbs * 2 ^ k / d = q at h1 ⊢
  generalize m.natAbs * 2 ^ k % d = r at h1 h2
  have hiff : q * d = m.natAbs * 2 ^ k ↔ r = 0 := by
    rw [← h1, Nat.mul_comm]; omega
  have hm : (m.natAbs * 2 ^ k : ℕ) = (d * q + r : ℕ) := h1.symm
  rcases lt_or_ge m 0 with h | h
  · have e : m * 2 ^ k = -((d * q + r : ℕ) : ℤ) := by
      rw [← hm]; push_cast; rw [abs_of_neg h]; ring
    rw [e]
    by_cases hr : r = 0
    · have e1 : -((d * q + r : ℕ) : ℤ) / (d : ℤ) = -(q : ℤ) := by
        rw [hr]; push_cast
        rw [show -((d : ℤ) * q + 0) = d * (-q) by ring, Int.mul_ediv_cancel_left _ hdz]
      have e2 : -((d * q + r : ℕ) : ℤ) % (d : ℤ) = 0 := by
        rw [hr]; push_cast
        rw [show -((d : ℤ) * q + 0) = d * (-q) by ring, Int.mul_emod_right]
      rw [e1, e2, ite_eq_left (hiff.2 hr)]
      simp only [h, ite_true, beq_self_eq_true, Nat.add_zero, Prod.mk.injEq, and_true]
      split_ifs <;> omega
    · have e3 : -((d * q + r : ℕ) : ℤ) = (d : ℤ) * (-(q : ℤ) - 1) + (d - r : ℤ) := by
        push_cast; ring
      have e1 : -((d * q + r : ℕ) : ℤ) / (d : ℤ) = -(q : ℤ) - 1 := by
        rw [e3, Int.mul_add_ediv_left _ _ hdz, Int.ediv_eq_zero_of_lt (by omega) (by omega)]
        ring
      have e2 : -((d * q + r : ℕ) : ℤ) % (d : ℤ) = d - r := by
        rw [e3, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [e1, e2, ite_eq_right (fun h => hr (hiff.1 h))]
      have e4 : ((d : ℤ) - r == 0) = false := by simp; omega
      have e5 : (-(q : ℤ) - 1).natAbs = q + 1 := by clear * -; omega
      have e6 : -(q : ℤ) - 1 < 0 := by clear * -; omega
      simp [h, e4, e5, e6]
  · have e : m * 2 ^ k = ((d * q + r : ℕ) : ℤ) := by
      rw [← hm]; push_cast; rw [abs_of_nonneg h]
    rw [e]
    have e1 : ((d * q + r : ℕ) : ℤ) / (d : ℤ) = q := by
      have : (d * q + r) / d = q := by
        rw [Nat.mul_add_div hd, Nat.div_eq_of_lt h2, Nat.add_zero]
      exact_mod_cast this
    have e2 : ((d * q + r : ℕ) : ℤ) % (d : ℤ) = r := by
      have : (d * q + r) % d = r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
      exact_mod_cast this
    rw [e1, e2]
    simp only [not_lt.2 h, ite_false, Int.natAbs_natCast, not_lt.2 (Int.natCast_nonneg q),
      Nat.add_zero, Prod.mk.injEq]
    by_cases hr : r = 0
    · simp [hiff.2 hr, hr]
    · simp [show ¬ q * d = m.natAbs * 2 ^ k from fun h => hr (hiff.1 h), hr]

/-- The parts of the weights of a row. -/
lemma weightsOf_eq (row : Array (ℕ × ℚ)) : weightsOf row =
    { ws := row.map fun p => Sweep.encode (dn fracBits p.2),
      abs := (row.map fun p => Sweep.encode (dn fracBits p.2)).foldl (fun s w => s + w / 2) 0,
      dev := row.foldl (fun t p => if exactQ fracBits p.2 then t else t + 1) 0 } := by
  have h : ∀ (t : ℕ) (p : ℕ × ℚ), (t + if exactQ fracBits p.2 = true then 0 else 1) =
      if exactQ fracBits p.2 = true then t else t + 1 := fun t p => by split_ifs <;> rfl
  simp only [weightsOf, roundOf_eq, Array.map_map, Function.comp_def, ← Array.foldl_toList,
    Array.toList_map, List.foldl_map, h]

/-- The terms of a rounded row. -/
lemma frow_terms (row : Array (ℕ × ℚ)) :
    (frow row).row.terms = row.map fun p => (p.1, dn fracBits p.2) := by
  refine Array.ext (by simp [Sweep.Row.terms, FRow.row, frow, weightsOf_eq]) fun i h1 h2 => ?_
  have h3 : i < row.size := by simpa using h2
  simp [Sweep.Row.terms, FRow.row, frow, weightsOf_eq, placesOf, Array.getD_eq_getD_getElem?, h3,
    Sweep.decode_encode]

/-- The sum of the sizes of the integers of a rounded row. -/
lemma frow_abs (row : Array (ℕ × ℚ)) : absRow (frow row).row.terms = (frow row).weights.abs := by
  have h : ∀ w : ℤ, Sweep.encode w / 2 = w.natAbs := fun w => by
    unfold Sweep.encode; split_ifs <;> omega
  rw [frow_terms]
  simp only [absRow, frow, weightsOf_eq, ← Array.foldl_toList, Array.toList_map, List.foldl_map, h]

/-- **Rows that share their parts are the rows, rounded.** -/
lemma frowsAt_eq (rows : Array (Array (ℕ × ℚ))) : frowsAt rows = rows.map frow := by
  have h1 : ∀ row : Array (ℕ × ℚ), placesOf row = (fun ix : Array ℕ =>
      ({ ix, top := ix.foldl (fun t j => max t (j + 1)) 0 } : Places)) (row.map (·.1)) := by
    intro row; simp only [placesOf, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
  have h2 : ∀ row : Array (ℕ × ℚ), weightsOf row = (fun q : Array ℚ =>
      ({ ws := q.map fun w => Sweep.encode (dn fracBits w),
         abs := (q.map fun w => Sweep.encode (dn fracBits w)).foldl (fun s w => s + w / 2) 0,
         dev := q.foldl (fun t w => if exactQ fracBits w then t else t + 1) 0 } : Weights))
        (row.map (·.2)) := by
    intro row
    simp only [weightsOf_eq, ← Array.foldl_toList, Array.toList_map, List.foldl_map, Array.map_map]
    rfl
  unfold frowsAt
  rw [Share.map_eq fun a b h => by rw [h1, h1, same_ix h],
    Share.map_eq fun a b h => by rw [h2, h2, same_ws h]]
  refine Array.ext (by simp) fun i _ _ => ?_
  simp [frow]

/-- **A rounded row is near the row**: by at most `X` for each weight that is not exact. -/
lemma frow_near {row : Array (ℕ × ℚ)} {s X : ℕ} {x : Array ℝ} (hx : ∀ j, |at0 x j| ≤ X)
    (hz : ∀ j < (frow row).places.top, z (s + j) = at0 x j) :
    |dotZ z s (frow row).row.terms.toList - 2 ^ fracBits * sdotR row x| ≤
      ((frow row).weights.dev * X : ℕ) := by
  have ht := (foldl_top row.toList 0).2
  rw [frow_terms]
  simp only [frow, placesOf, weightsOf_eq, ← Array.foldl_toList] at hz ⊢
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
    (hn : ∀ j < m, s + j < n) (hx : ∀ j, |at0 x j| ≤ X) (hz : ∀ j < m, z (s + j) = at0 x j)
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
  refine ⟨⟨fun p hp => ?_, fun h => absurd h (by simp), (frow_abs row).le,
    fun h => absurd h (by simp)⟩, ⟨?_, ?_, below_ok hb.1⟩⟩
  · have ht' := (foldl_top row.toList 0).2
    rw [frow_terms] at hp
    simp only [frow, placesOf, Array.toList_map, List.mem_map, ← Array.foldl_toList] at hp ht ⊢
    obtain ⟨q, hq, rfl⟩ := hp
    exact hn _ ((ht' q hq).trans_le ht)
  · push_cast; nlinarith
  · simp only [ite_true]; push_cast; nlinarith

lemma frowsOf_affine (hi : i < ops.size) : ∀ s rows b, ops.getD i default = .affine s rows b →
    (frowsOf ops).getD i #[] = rows.map frow := by
  intro s rows b hop
  have : ops[i]? = some (.affine s rows b) := by
    rw [Array.getElem?_eq_getElem hi]
    simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi] using hop
  simp [frowsOf, frowsAt_eq, Array.getD_eq_getD_getElem?, this]

/-- An output of an affine map. -/
lemma affine_at {s j : ℕ} {rows : Array (Array (ℕ × ℚ))} {b : Array ℚ} (h1 : j < rows.size)
    (h2 : j < b.size) : at0 (GOp.evalR vals (.affine s rows b)) j =
      ((at0 b j : ℚ) : ℝ) + sdotR (rows.getD j #[]) (node vals s) := by
  rw [GOp.evalR, at0_zipWith, dite_eq_left_of_eq_true (eq_true ⟨h1, h2⟩), at0_eq b,
    dite_eq_left_of_eq_true (eq_true h2)]
  simp [Array.getD_eq_getD_getElem?, h1]

/-- **The cells of an operation hold.** -/
theorem cellsOf_ok (h : KOk T ops vals (i + 1) d k) (hi : i < ops.size)
    (hr : ∀ s ∈ reads (ops.getD i default), s ≤ i)
    (hsz : isSoft (ops.getD i default) = true →
      (node vals (i + 1)).size = ((ops.getD i default).evalR vals).size)
    (hZ : ∀ j < (node vals (i + 1)).size,
      Z T vals (k.cells.size + j) = at0 (node vals (i + 1)) j) (ps : List (ℕ × ℚ)) :
    NodeOk (Z T vals) k.cells.size (node vals (i + 1)).size
      (cellsOf (frowsOf ops) ps k i (ops.getD i default)) := by
  have hB := h.st.box
  have hown := hB (i + 1)
  have herr := err_at h.st hi
  have hbox : ∀ j < (node vals (i + 1)).size,
      ((at0 (nodeB k.st.bs (i + 1)).1 j : ℚ) : ℝ) ≤ Z T vals (k.cells.size + j) ∧
        Z T vals (k.cells.size + j) ≤ ((at0 (nodeB k.st.bs (i + 1)).2 j : ℚ) : ℝ) :=
    fun j hj => by rw [hZ j hj]; exact hown.2.2 j
  have plane : ∀ g : Given, ∀ j < (node vals (i + 1)).size, Both (Z T vals) (k.cells.size + j)
      (planeCell k i (at0 (nodeB k.st.bs (i + 1)).1 j) (at0 (nodeB k.st.bs (i + 1)).2 j)
        (planeOf k.st i (ops.getD i default) g (softOf k.st.bs (ops.getD i default)) j 1)
        (planeOf k.st i (ops.getD i default) g (softOf k.st.bs (ops.getD i default)) j (-1))) := by
    intro g j hj
    have h1 := planeOf_le h.st hi hsz g j 1
    have h2 := planeOf_le h.st hi hsz g j (-1)
    refine planeCell_ok h (by omega) (by omega) (hbox j hj) ?_ ?_
    · rw [hZ j hj]; simpa using h1
    · rw [hZ j hj]; simpa using h2
  have hrows := frowsOf_affine (ops := ops) hi
  have hok := h.st.ok i hi
  generalize ops.getD i default = op at *
  have leaky : ∀ (a : ℚ) (s : ℕ), s ≤ i → isSmooth op = false →
      op.evalR vals = (node vals s).map (leakyRR a) →
      ∀ g : Given, ∀ j < (node vals (i + 1)).size, Both (Z T vals) (k.cells.size + j)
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
    rw [h2, at0_leaky, ← hZ j hj] at h3
    have h4 := (hB s).2.2 j
    split_ifs with c1 c2
    · have hjs : j < (node vals s).size := (hB s).1 ▸ c1.1
      obtain ⟨k1, k2⟩ := h.at_ok (show s < i + 1 by omega) hjs
      refine sumCell_ok (fun t ht => ?_) (hbox j hj).1 ?_
      · simp only [List.mem_singleton] at ht
        omega
      · have : (0 : ℝ) ≤ at0 (node vals s) j := le_trans (by exact_mod_cast c1.2) h4.1
        simpa [k2, leakyRR, this] using h3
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
    rw [hrows s rows b rfl, hown.1]
    refine entries_ok fun j hj => ?_
    have hs : s ≤ i := hr s (by simp [reads])
    split_ifs with hc
    · have h6 : j < rows.size := by simpa using hc.1
      have h3 := herr rfl j
      have h4 : (rows.map frow).getD j default = frow (rows.getD j #[]) := by
        simp [Array.getD_eq_getD_getElem?, h6]
      rw [affine_at h6 hc.2] at h3
      rw [h4]
      refine affineCell_ok (x := node vals s) (fun t ht => ?_) (boxSize_le (hB s)) (fun t ht => ?_)
        (hbox j hj) ?_
      · have := (h.at_ok (show s < i + 1 by omega) ((hB s).1 ▸ ht)).1
        unfold Known.at at this; omega
      · exact (h.at_ok (show s < i + 1 by omega) ((hB s).1 ▸ ht)).2
      · rw [hZ j hj]; exact h3
    · exact boxCell_ok (hbox j hj)
  | add a b =>
    unfold cellsOf
    dsimp only
    rw [hown.1]
    refine entries_ok fun j hj => ?_
    have ha : a ≤ i := hr a (by simp [reads])
    have hb : b ≤ i := hr b (by simp [reads])
    have hs : (node vals a).size = (node vals b).size := by
      rw [← (hB a).1, ← (hB b).1]; simpa [GOp.fits] using hok
    split_ifs with hc
    · have hja : j < (node vals a).size := (hB a).1 ▸ hc
      have hjb : j < (node vals b).size := hs ▸ hja
      have h3 := herr rfl j
      obtain ⟨a1, a2⟩ := h.at_ok (show a < i + 1 by omega) hja
      obtain ⟨b1, b2⟩ := h.at_ok (show b < i + 1 by omega) hjb
      rw [GOp.evalR, at0_zipWith', ite_eq_left ⟨hja, hjb⟩, ← hZ j hj, ← a2, ← b2] at h3
      refine sumCell_ok (fun t ht => ?_) (hbox j hj).1 ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> omega
      · simpa using h3
    · exact boxCell_ok (hbox j hj)
  | relu s =>
    unfold cellsOf
    dsimp only
    rw [hown.1]
    exact entries_ok fun j hj =>
      leaky 0 s (hr s (by simp [reads])) rfl (relu_leaky _) _ j hj
  | leaky s a =>
    unfold cellsOf
    dsimp only
    rw [hown.1]
    exact entries_ok fun j hj => leaky a s (hr s (by simp [reads])) rfl rfl _ j hj
  | _ =>
    unfold cellsOf
    dsimp only
    rw [hown.1]
    exact entries_ok fun j hj => plane _ j hj

/-! ### The difference of a node from its twin -/

/-- What an operation needs for its cells. -/
def OpOk (ops : Array GOp) (vals : Array (Array ℝ)) : Prop :=
  ∀ i < ops.size, (∀ s ∈ reads (ops.getD i default), s ≤ i) ∧
    (isSoft (ops.getD i default) = true →
      (node vals (i + 1)).size = ((ops.getD i default).evalR vals).size)

lemma opOk_of_run {ar : Arith} (hR : Run ar ops vals) : OpOk ops vals :=
  fun i hi => ⟨hR.before i hi, hR.size i hi⟩

/-- The input. -/
lemma start_ok {st : State} (hS : Good ops st vals) : KOk T ops vals 1 0 (start st) := by
  have h0 := hS.box 0
  have ha : atV T vals 0 = none := by
    cases h : atV T vals 0 with
    | none => rfl
    | some s => exact absurd (atV_some h).1 (by omega)
  have hD : D T vals 0 = 0 := firstOf_zero _
  have hF0 : F T vals 0 = 0 := by simp [F, hD, dsz, ha]
  have hF : D T vals 1 = (node vals 0).size := by rw [D_succ, hF0, Nat.zero_add]
  have key : ∀ n < (node vals 0).size, Z T vals n = at0 (node vals 0) n := fun n hn => by
    have := Z_node (T := T) hn; rwa [hF0, Nat.zero_add] at this
  have hsz : (start st).cells.size = (node vals 0).size := by simp [start, h0.1]
  have hcell : ∀ n < (start st).cells.size,
      Both (Z T vals) n ((start st).cells.getD n default) := by
    intro n hn
    have hn' : n < (nodeB st.bs 0).1.size := by simpa [start] using hn
    have : (start st).cells.getD n default =
        boxCell (at0 (nodeB st.bs 0).1 n) (at0 (nodeB st.bs 0).2 n) := by
      simp [start, Array.getD_eq_getD_getElem?, hn']
    rw [this]
    exact boxCell_ok (by rw [key n (h0.1 ▸ hn')]; exact h0.2.2 n)
  refine ⟨hS, fun i hi => ?_, rfl, fun i hi => ?_, rfl, ?_, rfl, by rw [hsz, hF]; rfl,
    fun n hn => (hcell n hn).1, fun n hn => (hcell n hn).2, by simp [start], fun n hn => ?_⟩
  · obtain rfl : i = 0 := by omega
    simp [start, hF0]
  · obtain rfl : i = 0 := by omega
    simp [start, hD]
  · have := dvals_push (T := T) (vals := vals) (M := 0) (bs := #[]) (b := (#[], #[])) rfl
      (fun i => by
        rw [node_out (by simp [dvals])]
        simp [nodeB, boxA_empty]) (by simp [dval, ha, boxA_empty])
    exact this
  · rw [hsz] at hn
    rw [key n hn]; exact (h0.2.2 n).1

lemma getD_append {α : Type} (a b : Array α) (x : α) (n : ℕ) :
    (a ++ b).getD n x = if n < a.size then a.getD n x else b.getD (n - a.size) x := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append]
  split_ifs <;> rfl

/-- Cells and lower ends added to those known. -/
lemma append_ok (h : KOk T ops vals m d k) {new : Array Cell} {l : Array ℚ} {w : ℕ → ℝ} {M : ℕ}
    (hc : NodeOk (Z T vals) k.cells.size M new) (hl : l.size = M)
    (hw : ∀ j < M, Z T vals (k.cells.size + j) = w j) (hlo : ∀ j < M, ((at0 l j : ℚ) : ℝ) ≤ w j) :
    (k.cells ++ new).size = k.cells.size + M ∧
    (∀ n < (k.cells ++ new).size, Both (Z T vals) n ((k.cells ++ new).getD n default)) ∧
    (k.lo ++ l).size = (k.cells ++ new).size ∧
    ∀ n < (k.cells ++ new).size, ((at0 (k.lo ++ l) n : ℚ) : ℝ) ≤ Z T vals n := by
  have hs : (k.cells ++ new).size = k.cells.size + M := by rw [Array.size_append, hc.1]
  refine ⟨hs, fun n hn => ?_, by rw [Array.size_append, h.loS, hl, hs], fun n hn => ?_⟩
  · rw [getD_append]
    by_cases hlt : n < k.cells.size
    · rw [ite_eq_left hlt]; exact ⟨h.wf n hlt, h.ok n hlt⟩
    · rw [ite_eq_right hlt]
      have := hc.2 (n - k.cells.size) (by omega)
      rwa [show k.cells.size + (n - k.cells.size) = n by omega] at this
  · unfold at0
    rw [getD_append, h.loS]
    split_ifs with hlt
    · exact h.lo n hlt
    · have h1 := hw (n - k.cells.size) (by omega)
      rw [show k.cells.size + (n - k.cells.size) = n by omega] at h1
      rw [h1]; exact hlo _ (by omega)

/-- The rows of the differences are right. -/
def RowsOk (T : Twins) (ops : Array GOp) : Prop :=
  ∀ i s c rows b c' rows' b', T.of.getD (i + 1) none = some (s + 1) →
    ops.getD i default = .affine c rows b → ops.getD s default = .affine c' rows' b' →
      ∀ j < (T.rows.getD i #[]).size, (T.rows.getD i #[]).getD j default =
        frow (lessRow (rows.getD j #[]) (rows'.getD j #[]))

lemma rowsOk_twinsOf (ps : List (ℕ × ℕ)) : RowsOk (twinsOf ops ps) ops := by
  intro i s c rows b c' rows' b' h1 h2 h3 j hj
  have hi : i < ops.size := by
    by_contra hn
    have : ops.getD i default = default := by
      simp [Array.getD_eq_getD_getElem?, show ¬ i < ops.size from hn]
    simp [twinsOf, Array.getD_eq_getD_getElem?, show ¬ i < ops.size from hn] at hj
  have hrow : (twinsOf ops ps).rows.getD i #[] = (Array.range rows.size).map fun j =>
      frow (lessRow (rows.getD j #[]) (rows'.getD j #[])) := by
    have h1' : (ps.foldl (fun a p => a.setIfInBounds p.2 (some p.1))
      (Array.replicate (ops.size + 1) none)).getD (i + 1) none = some (s + 1) := h1
    unfold twinsOf
    dsimp only
    generalize ps.foldl (fun a p => a.setIfInBounds p.2 (some p.1))
      (Array.replicate (ops.size + 1) (none : Option ℕ)) = tw at h1'
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, ite_eq_left hi,
      Option.map_some, Option.getD_some, h2, h1']
    dsimp only
    rw [h3]
  rw [hrow] at hj ⊢
  have hj' : j < rows.size := by simpa using hj
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, ite_eq_left hj',
    Option.map_some, Option.getD_some]

lemma lessRow_sum (a b : Array (ℕ × ℚ)) (x : Array ℝ) :
    sdotR (lessRow a b) x = sdotR a x - sdotR b x := by
  rw [sdotR_eq, sdotR_eq, sdotR_eq]
  unfold lessRow
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    rw [← Array.all_toList, Array.toList_zipWith] at h2
    rw [Array.toList_zipWith]
    have h1' : a.toList.length = b.toList.length := by simpa using h1
    generalize a.toList = l at h1' h2
    generalize b.toList = l' at h1' h2
    clear h1
    induction l generalizing l' with
    | nil => cases l' with
      | nil => simp
      | cons _ _ => simp at h1'
    | cons p l ih => cases l' with
      | nil => simp at h1'
      | cons q l' =>
        simp only [List.zipWith_cons_cons, List.all_cons, id_eq, Bool.and_eq_true, beq_iff_eq] at h2
        have := ih l' (by simpa using h1') h2.2
        simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons]
        rw [this, h2.1]; push_cast; ring
  · simp only [Array.toList_append, Array.toList_map, List.map_append, List.sum_append,
      List.map_map]
    have : ∀ l : List (ℕ × ℚ), (l.map ((fun p : ℕ × ℚ => (p.2 : ℝ) * at0 x p.1) ∘
        fun q => (q.1, -q.2))).sum = -(l.map fun p => (p.2 : ℝ) * at0 x p.1).sum := by
      intro l
      induction l with
      | nil => simp
      | cons p l ih =>
        rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
        simp only [Function.comp_apply]; push_cast; ring
    rw [this]; ring

/-- A row of a sum of vectors. -/
lemma sdotR_add (r : Array (ℕ × ℚ)) {x y v : Array ℝ} (h : ∀ j, at0 x j = at0 y j + at0 v j) :
    sdotR r x = sdotR r y + sdotR r v := by
  rw [sdotR_eq, sdotR_eq, sdotR_eq]
  induction r.toList with
  | nil => simp
  | cons p l ih => simp only [List.map_cons, List.sum_cons]; rw [ih, h]; ring

lemma shift_dot (s : ℕ) (l : List (ℕ × ℤ)) :
    dotZ z 0 (l.map fun p => (s + p.1, p.2)) = dotZ z s l := by
  simp [dotZ, List.map_map, Function.comp_def]

lemma frow_top (row : Array (ℕ × ℚ)) : ∀ p ∈ (frow row).row.terms.toList,
    p.1 < (frow row).places.top := by
  intro p hp
  have ht := (foldl_top row.toList 0).2
  rw [frow_terms] at hp
  simp only [frow, placesOf, Array.toList_map, List.mem_map, ← Array.foldl_toList] at hp ⊢
  obtain ⟨q, hq, rfl⟩ := hp
  exact ht q hq

/-- **The cell of the difference of two affine maps.** -/
lemma lessCell_ok {s m X : ℕ} {dr : Array (ℕ × ℚ)} {b e l u t : ℚ} {x : Array ℝ} {tv : ℝ}
    {r : Option (FRow × ℕ × ℕ × ℕ)} (_ht : (t : ℝ) = t)
    (hn : ∀ j < m, s + j < n) (hx : ∀ j, |at0 x j| ≤ X) (hz : ∀ j < m, z (s + j) = at0 x j)
    (hr : ∀ q, r = some q → ∃ (row : Array (ℕ × ℚ)) (v : Array ℝ), q.1 = frow row ∧
      tv = sdotR row v ∧ (∀ j < q.2.2.1, q.2.1 + j < n) ∧ (∀ j, |at0 v j| ≤ q.2.2.2) ∧
        ∀ j < q.2.2.1, z (q.2.1 + j) = at0 v j)
    (hr' : r = none → tv = 0)
    (hb : (l : ℝ) ≤ z n ∧ z n ≤ u) (h : |z n - (b + sdotR dr x + tv)| ≤ e) :
    Both z n (lessCell r (frow dr) s m X b e l u) := by
  unfold lessCell
  dsimp only
  split_ifs with ht
  swap
  · exact boxCell_ok hb
  obtain ⟨ht1, ht2⟩ := ht
  have h1 := frow_near (row := dr) hx (z := z) (s := s) fun j hj => hz j (by omega)
  -- the row of the cell and what its rounding may cost
  have key : ∃ (row : Array (ℕ × ℤ)) (loss : ℕ), lessTerms r (frow dr) s X = (row, loss) ∧
      (∀ p ∈ row.toList, p.1 < n) ∧
      |dotZ z 0 row.toList - 2 ^ fracBits * (sdotR dr x + tv)| ≤ (loss : ℕ) := by
    have m1 : ∀ p ∈ ((frow dr).row.terms.map fun p => (s + p.1, p.2)).toList, p.1 < n := by
      intro p hp
      rw [Array.toList_map, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact hn _ ((frow_top dr q hq).trans_le ht1)
    cases r with
    | none =>
      refine ⟨_, _, rfl, m1, ?_⟩
      rw [Array.toList_map, shift_dot, hr' rfl, add_zero]; exact h1
    | some q =>
      obtain ⟨r, o, m', X'⟩ := q
      obtain ⟨row, v, rfl, hv, hn', hx', hz'⟩ := hr _ rfl
      simp only [Option.all_some, decide_eq_true_eq] at ht2
      dsimp only at hn' hx' hz' ⊢
      have h2 := frow_near (row := row) hx' (z := z) (s := o) fun j hj => hz' j (by omega)
      refine ⟨_, _, rfl, fun p hp => ?_, ?_⟩
      · rw [Array.toList_append, List.mem_append] at hp
        rcases hp with hp | hp
        · exact m1 p hp
        · rw [Array.toList_map, List.mem_map] at hp
          obtain ⟨q, hq, rfl⟩ := hp
          exact hn' _ ((frow_top row q hq).trans_le ht2)
      · have e1 : dotZ z 0 (((frow dr).row.terms.map fun p => (s + p.1, p.2)) ++
            (frow row).row.terms.map fun p => (o + p.1, p.2)).toList =
            dotZ z s (frow dr).row.terms.toList + dotZ z o (frow row).row.terms.toList := by
          rw [Array.toList_append, Array.toList_map, Array.toList_map, ← shift_dot (z := z) s,
            ← shift_dot (z := z) o]
          simp [dotZ]
        rw [e1, hv]
        have h3 := abs_add_le (dotZ z s (frow dr).row.terms.toList - 2 ^ fracBits * sdotR dr x)
          (dotZ z o (frow row).row.terms.toList - 2 ^ fracBits * sdotR row v)
        push_cast at h1 h2 ⊢
        refine le_trans (le_of_eq ?_) (h3.trans (add_le_add h1 h2))
        congr 1; ring
  obtain ⟨row, loss, hrow, hlt, hdot⟩ := key
  rw [hrow]
  dsimp only
  have h2 := dn_le fracBits (b - e)
  have h3 := dn_le fracBits (-b - e)
  push_cast at h2 h3
  obtain ⟨a1, a2⟩ := abs_le.1 hdot
  obtain ⟨a3, a4⟩ := abs_le.1 h
  have hp : (0 : ℝ) < 2 ^ fracBits := by positivity
  have a5 := mul_le_mul_of_nonneg_left a3 hp.le
  have a6 := mul_le_mul_of_nonneg_left a4 hp.le
  refine ⟨⟨fun p hp => ?_, fun h => absurd h (by simp), by simp,
    fun h => absurd h (by simp)⟩, ⟨?_, ?_, below_ok hb.1⟩⟩
  · dsimp only; rw [Nat.zero_add]; exact hlt p (by simpa using hp)
  · dsimp only; rw [Sweep.terms_of]; push_cast; nlinarith
  · simp only [ite_true, Sweep.terms_of]; push_cast; nlinarith

lemma relu_less (x y : ℝ) : -leakyRR 0 (-(x - y)) ≤ max 0 x - max 0 y ∧
    max 0 x - max 0 y ≤ leakyRR 0 (x - y) := by
  unfold leakyRR
  constructor
  · split_ifs with h
    · rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
        simp only [max_eq_right, max_eq_left, hx, hy] <;> linarith
    · have : y ≤ x := by linarith
      have := max_le_max (le_refl (0 : ℝ)) this
      push_cast; linarith
  · split_ifs with h
    · rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
        simp only [max_eq_right, max_eq_left, hx, hy] <;> linarith
    · have : x ≤ y := by linarith
      have := max_le_max (le_refl (0 : ℝ)) this
      push_cast; linarith

/-- **The planes around what a ReLU adds to its twin.** -/
lemma lessPlane_le {c j : ℕ} {l u e : ℚ} {x y t : ℝ} (h1 : (l : ℝ) ≤ x - y) (h2 : x - y ≤ u)
    (h : |t - (max 0 x - max 0 y)| ≤ e) {w : ℕ → ℕ → ℝ} (hw : w c j = x - y) :
    ((lessPlane c l u e j 1).1.map fun t => (t.2.2 : ℝ) * w t.1 t.2.1).sum +
        (lessPlane c l u e j 1).2 ≤ t ∧
      ((lessPlane c l u e j (-1)).1.map fun t => (t.2.2 : ℝ) * w t.1 t.2.1).sum +
        (lessPlane c l u e j (-1)).2 ≤ -t := by
  obtain ⟨a1, a2⟩ := abs_le.1 h
  obtain ⟨b1, b2⟩ := relu_less x y
  constructor
  · simp only [lessPlane, show (0 : ℚ) ≤ 1 by norm_num, ite_true, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, hw]
    generalize leakySlope 0 (-1) (-u) (-l) = q
    have := leakyConst_le (a := 0) (A := -1) (d := q) (l := -u) (u := -l) (z := -(x - y))
      (by push_cast; linarith) (by push_cast; linarith)
    push_cast at this ⊢
    linarith
  · simp only [lessPlane, show ¬ (0 : ℚ) ≤ -1 by norm_num, ite_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, hw]
    generalize leakySlope 0 (-1) l u = q
    have := leakyConst_le (a := 0) (A := -1) (d := q) h1 h2
    push_cast at this ⊢
    linarith

/-- What is known of the difference of the inputs of two ReLUs. -/
lemma KOk.dif_box (h : KOk T ops vals m d k) {c c' : ℕ} (hc : c < m + d)
    (ht : atV T vals c = some c') : BoxA (nodeB k.dbox c).1 (nodeB k.dbox c).2 (dif vals c c') := by
  have := h.dbox c
  rw [dvals_node hc] at this
  simpa [dval, ht] using this

/-- **The box of a difference holds it.** -/
lemma lessBox_ok (h : KOk T ops vals (i + 1) 0 k) (hO : OpOk ops vals) (hi : i < ops.size) {s : ℕ}
    (hs : atV T vals (i + 1) = some s) :
    BoxA (lessBox T ops k i s).1 (lessBox T ops k i s).2 (dif vals (i + 1) s) := by
  obtain ⟨hlt, hsz⟩ := atV_some hs
  have h1 := h.st.box (i + 1)
  have h2 := h.st.box s
  have hd := dif_at hsz
  have base : BoxA (Array.zipWith (· - ·) (nodeB k.st.bs (i + 1)).1 (nodeB k.st.bs s).2)
      (Array.zipWith (· - ·) (nodeB k.st.bs (i + 1)).2 (nodeB k.st.bs s).1)
      (dif vals (i + 1) s) := by
    refine ⟨by simp [dif, h1.1, h2.2.1], by simp [dif, h1.2.1, h2.1], fun j => ?_⟩
    rw [hd, at0_zipWith', at0_zipWith', h1.1, h1.2.1, h2.1, h2.2.1]
    split_ifs with hj
    · push_cast
      constructor <;> linarith [(h1.2.2 j).1, (h1.2.2 j).2, (h2.2.2 j).1, (h2.2.2 j).2]
    · rw [at0_out (x := node vals (i + 1)) (by omega), at0_out (x := node vals s) (by omega)]
      simp
  unfold lessBox
  have hrd := (hO i hi).1
  have e1 := err_at (vals := vals) h.st hi
  have e2 : s - 1 < ops.size → _ := err_at (vals := vals) h.st (i := s - 1)
  clear hO
  generalize ops.getD i default = op at hrd e1 ⊢
  generalize ops.getD (s - 1) default = op' at e2 ⊢
  dsimp only
  split
  · next c c' =>
    split_ifs with hc
    · obtain ⟨hs0, hc⟩ := hc
      rw [h.atB] at hc
      obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      rw [Nat.add_sub_cancel] at e2 ⊢
      have hci : c ≤ i := hrd c (by simp [reads])
      have hx := h.dif_box (by omega) hc
      have hcs := (atV_some hc).2
      replace e1 := e1 rfl
      replace e2 := e2 (by omega) rfl
      refine ⟨by simpa using base.1, by simpa using base.2.1, fun j => ?_⟩
      by_cases hj : j < (dif vals (i + 1) (s + 1)).size
      swap
      · rw [at0_out (x := dif _ _ _) (by omega), at0_out (by simpa [base.1] using hj),
          at0_out (by simpa [base.2.1] using hj)]
        simp
      have b := base.2.2 j
      have b0 := hx.2.2 j
      have r1 := e1 j
      have r2 := e2 j
      simp only [GOp.evalR] at r1 r2
      rw [relu_leaky, at0_leaky, ← relu_leaky_one] at r1 r2
      rw [dif_at hcs] at b0
      obtain ⟨b1, b2⟩ := relu_less (at0 (node vals c) j) (at0 (node vals c') j)
      obtain ⟨r3, r4⟩ := abs_le.1 r1
      obtain ⟨r5, r6⟩ := abs_le.1 r2
      rw [at0_mapIdx _ _ (base.1 ▸ hj), at0_mapIdx _ _ (base.2.1 ▸ hj)]
      push_cast
      have g1 : min 0 ((at0 (nodeB k.dbox c).1 j : ℚ) : ℝ) ≤
          -leakyRR 0 (-(at0 (node vals c) j - at0 (node vals c') j)) := by
        unfold leakyRR
        split_ifs with hh
        · exact (min_le_right _ _).trans (by linarith)
        · exact (min_le_left _ _).trans (by simp)
      have g2 : leakyRR 0 (at0 (node vals c) j - at0 (node vals c') j) ≤
          max 0 ((at0 (nodeB k.dbox c).2 j : ℚ) : ℝ) := by
        unfold leakyRR
        split_ifs with hh
        · exact le_trans (by linarith) (le_max_right _ _)
        · exact le_trans (by simp) (le_max_left _ _)
      rw [hd] at b ⊢
      exact ⟨max_le b.1 (by linarith), le_min b.2 (by linarith)⟩
    · exact base
  · exact base

/-- The cell of the difference of two ReLUs whose inputs are twins. -/
lemma lessRelu_ok (h : KOk T ops vals (i + 1) 0 k) {c c' j : ℕ} (hc : c ≤ i)
    (hcc : atV T vals c = some c') {l u e : ℚ}
    (hb : (l : ℝ) ≤ Z T vals (k.cells.size + j) ∧ Z T vals (k.cells.size + j) ≤ u)
    (hr : |Z T vals (k.cells.size + j) - (max 0 (at0 (node vals c) j) -
      max 0 (at0 (node vals c') j))| ≤ e) :
    Both (Z T vals) (k.cells.size + j)
      (if ¬ j < (nodeB k.st.bs c).1.size then boxCell l u
      else if 0 ≤ at0 (nodeB k.st.bs c).1 j ∧ 0 ≤ at0 (nodeB k.st.bs c').1 j then
        sumCell #[k.dat c j] e l
      else if at0 (nodeB k.st.bs c).2 j ≤ 0 ∧ at0 (nodeB k.st.bs c').2 j ≤ 0 then sumCell #[] e l
      else
        let p := intPlane fracBits k.dat k.lo
          (lessPlane c (at0 (nodeB k.dbox c).1 j) (at0 (nodeB k.dbox c).2 j) e j 1)
        let q := intPlane fracBits k.dat k.lo
          (lessPlane c (at0 (nodeB k.dbox c).1 j) (at0 (nodeB k.dbox c).2 j) e j (-1))
        { lo := .of p.1, ng := .of q.1, c := p.2, d := q.2, e := below l,
          abs := max (absRow p.1) (absRow q.1) }) := by
  have hB := h.st.box
  have hcs := (atV_some hcc).2
  by_cases j0 : j < (nodeB k.st.bs c).1.size
  swap
  · rw [ite_eq_left j0]; exact boxCell_ok hb
  rw [ite_eq_right (not_not.2 j0)]
  rw [(hB c).1] at j0
  obtain ⟨d1, d2⟩ := h.dat_ok (show c < i + 1 + 0 by omega) (by omega) hcc j0
  have bx := (hB c).2.2 j
  have bx' := (hB c').2.2 j
  split_ifs with ha hn
  · -- both on
    rw [max_eq_right ((show (0 : ℝ) ≤ _ by exact_mod_cast ha.1).trans bx.1),
      max_eq_right ((show (0 : ℝ) ≤ _ by exact_mod_cast ha.2).trans bx'.1)] at hr
    refine sumCell_ok (fun t ht => ?_) hb.1 ?_
    · simp only [List.mem_singleton] at ht
      omega
    · simpa [d2] using hr
  · -- both off
    rw [max_eq_left (bx.2.trans (by exact_mod_cast hn.1)),
      max_eq_left (bx'.2.trans (by exact_mod_cast hn.2))] at hr
    exact sumCell_ok (by simp) hb.1 (by simpa using hr)
  · have bd := (h.dif_box (show c < i + 1 + 0 by omega) hcc).2.2 j
    rw [dif_at hcs] at bd
    obtain ⟨p1, p2⟩ := lessPlane_le (c := c) (j := j) bd.1 bd.2 hr
      (w := fun _ _ => at0 (node vals c) j - at0 (node vals c') j) rfl
    have reads1 : ∀ A : ℚ, ∀ t ∈ (lessPlane c (at0 (nodeB k.dbox c).1 j)
        (at0 (nodeB k.dbox c).2 j) e j A).1, k.dat t.1 t.2.1 < k.cells.size ∧
        Z T vals (k.dat t.1 t.2.1) = at0 (node vals c) j - at0 (node vals c') j := by
      intro A t ht
      have : t.1 = c ∧ t.2.1 = j := by
        unfold lessPlane at ht
        dsimp only at ht
        split_ifs at ht <;> (rw [List.mem_singleton] at ht; subst ht; exact ⟨rfl, rfl⟩)
      rw [this.1, this.2]; exact ⟨d1, d2⟩
    obtain ⟨a1, a2⟩ := intPlane_le h.lo fracBits (ix := k.dat)
      (w := fun _ _ => at0 (node vals c) j - at0 (node vals c') j) (reads1 1)
    obtain ⟨b1, b2⟩ := intPlane_le h.lo fracBits (ix := k.dat)
      (w := fun _ _ => at0 (node vals c) j - at0 (node vals c') j) (reads1 (-1))
    have hw : (0 : ℝ) ≤ 2 ^ fracBits := by positivity
    have c1 := mul_le_mul_of_nonneg_left p1 hw
    have c2 := mul_le_mul_of_nonneg_left p2 hw
    refine ⟨⟨fun t ht => ?_, fun _ t ht => ?_, by simp, by simp⟩, ⟨?_, ?_, below_ok hb.1⟩⟩
    · have := a1 t (by simpa using ht); dsimp only; omega
    · have := b1 t (by simpa using ht); dsimp only; omega
    · dsimp only; rw [Sweep.terms_of]; linarith
    · simp only [Bool.false_eq_true, ite_false, Sweep.terms_of]; linarith

/-- **The cells of a difference hold.** -/
lemma lessCells_ok (hT : RowsOk T ops) (h : KOk T ops vals (i + 1) 0 k) (hO : OpOk ops vals)
    (hi : i < ops.size) {s : ℕ} (hs : atV T vals (i + 1) = some s)
    {box : Array ℚ × Array ℚ} (hbox : BoxA box.1 box.2 (dif vals (i + 1) s)) :
    NodeOk (Z T vals) k.cells.size (node vals (i + 1)).size
      (lessCells T ops (frowsOf ops) k i s box) := by
  obtain ⟨hlt, hsz⟩ := atV_some hs
  have hB := h.st.box
  have hsize : k.cells.size = D T vals (i + 1) := by rw [h.size, ite_eq_left rfl]
  have hZ : ∀ j < (node vals (i + 1)).size, Z T vals (k.cells.size + j) =
      at0 (node vals (i + 1)) j - at0 (node vals s) j := fun j hj => by
    rw [hsize]; exact Z_dif hs hj
  have hb : ∀ j < (node vals (i + 1)).size, ((at0 box.1 j : ℚ) : ℝ) ≤ Z T vals (k.cells.size + j) ∧
      Z T vals (k.cells.size + j) ≤ ((at0 box.2 j : ℚ) : ℝ) := fun j hj => by
    rw [hZ j hj, ← dif_at hsz]; exact hbox.2.2 j
  have boxes : NodeOk (Z T vals) k.cells.size (node vals (i + 1)).size
      ((Array.range (node vals (i + 1)).size).map fun j => boxCell (at0 box.1 j) (at0 box.2 j)) :=
    entries_ok fun j hj => boxCell_ok (hb j hj)
  have hof : T.of.getD (i + 1) none = some s := by
    unfold atV at hs
    split at hs
    · exact absurd hs (by simp)
    · next s' hs' =>
      split_ifs at hs
      rw [hs']; exact hs
  cases s with
  | zero =>
    unfold lessCells
    dsimp only
    rw [(hB (i + 1)).1, ite_eq_left rfl]
    exact boxes
  | succ s =>
  unfold lessCells
  have hsi : s < ops.size := by omega
  have hrd := (hO i hi).1
  have hrd' := (hO s hsi).1
  have e1 := err_at h.st hi
  have e2 := err_at h.st hsi
  have hok := h.st.ok i hi
  have hfrows := frowsOf_affine (ops := ops) hi
  have hrow := hT i s
  clear hO
  rw [Nat.add_sub_cancel]
  generalize ops.getD i default = op at hrd e1 hok hfrows hrow ⊢
  generalize ops.getD s default = op' at hrd' e2 hrow ⊢
  dsimp only
  rw [(hB (i + 1)).1, ite_eq_right (Nat.succ_ne_zero s)]
  split
  · next c rows b c' rows' b' =>
    replace e1 := e1 rfl
    replace e2 := e2 rfl
    have hc : c ≤ i := hrd c (by simp [reads])
    have hc' : c' ≤ s := hrd' c' (by simp [reads])
    by_cases hcc : c ≠ c' ∧ T.at k.st.bs c ≠ some c'
    · rw [ite_eq_left hcc]; exact boxes
    rw [ite_eq_right hcc]
    refine entries_ok fun j hj => ?_
    by_cases hall : j < rows.size ∧ j < b.size ∧ j < rows'.size ∧ j < b'.size ∧
        j < (T.rows.getD i #[]).size ∧ j < ((frowsOf ops).getD i #[]).size
    swap
    · rw [ite_eq_right hall]; exact boxCell_ok (hb j hj)
    rw [ite_eq_left hall]
    obtain ⟨j1, j2, j3, j4, j5, j6⟩ := hall
    by_cases h0 : c = c'
    · -- the same input
      subst h0
      rw [ite_eq_left rfl]
      have r1 := e1 j
      have r2 := e2 j
      rw [affine_at j1 j2] at r1
      rw [affine_at j3 j4] at r2
      rw [hrow c rows b c rows' b' hof rfl rfl j j5]
      refine lessCell_ok (t := 0) (tv := 0) rfl
        (fun t ht => ?_) (boxSize_le (hB c)) (fun t ht => ?_) (by simp) (fun _ => rfl) (hb j hj) ?_
      · exact (h.at_ok (show c < i + 1 by omega) ((hB c).1 ▸ ht)).1.trans_le (by omega)
      · exact (h.at_ok (show c < i + 1 by omega) ((hB c).1 ▸ ht)).2
      · rw [hZ j hj, lessRow_sum]
        obtain ⟨r3, r4⟩ := abs_le.1 r1
        obtain ⟨r5, r6⟩ := abs_le.1 r2
        rw [abs_le]; push_cast
        constructor <;> linarith
    · -- inputs that are twins
      rw [ite_eq_right h0]
      have htw : atV T vals c = some c' := by
        rw [← h.atB]; by_contra hn; exact hcc ⟨h0, hn⟩
      have hcs := (atV_some htw).2
      have r1 := e1 j
      have r2 := e2 j
      rw [affine_at j1 j2, sdotR_add (y := node vals c') (v := dif vals c c') _
        (fun t => by rw [dif_at hcs]; ring)] at r1
      rw [affine_at j3 j4] at r2
      rw [hrow c rows b c' rows' b' hof rfl rfl j j5, hfrows c rows b rfl]
      have hfr : (rows.map frow).getD j default = frow (rows.getD j #[]) := by
        simp [Array.getD_eq_getD_getElem?, j1]
      rw [hfr]
      refine lessCell_ok (t := 0) (tv := sdotR (rows.getD j #[]) (dif vals c c')) rfl
        (fun t ht => ?_) (boxSize_le (hB c')) (fun t ht => ?_) (fun q hq => ?_)
        (fun hn => absurd hn (by simp)) (hb j hj) ?_
      · exact (h.at_ok (show c' < i + 1 by omega) ((hB c').1 ▸ ht)).1.trans_le (by omega)
      · exact (h.at_ok (show c' < i + 1 by omega) ((hB c').1 ▸ ht)).2
      · obtain rfl := (Option.some.inj hq).symm
        refine ⟨_, _, rfl, rfl, fun t ht => ?_, boxSize_le (h.dif_box (by omega) htw),
          fun t ht => ?_⟩
        · dsimp only at ht ⊢
          rw [(hB c').1, hcs] at ht
          exact (h.dat_ok (by omega) (by omega) htw ht).1.trans_le (by omega)
        · dsimp only at ht ⊢
          rw [(hB c').1, hcs] at ht
          rw [dif_at hcs]
          exact (h.dat_ok (by omega) (by omega) htw ht).2
      · rw [hZ j hj, lessRow_sum]
        obtain ⟨r3, r4⟩ := abs_le.1 r1
        obtain ⟨r5, r6⟩ := abs_le.1 r2
        rw [abs_le]; push_cast
        constructor <;> linarith
  · next p q p' q' =>
    replace e1 := e1 rfl
    replace e2 := e2 rfl
    have hp : p ≤ i := hrd p (by simp [reads])
    have hq : q ≤ i := hrd q (by simp [reads])
    have hpq : (node vals p).size = (node vals q).size := by
      rw [← (hB p).1, ← (hB q).1]; simpa [GOp.fits] using hok
    by_cases hcc : p ≠ p' ∧ T.at k.st.bs p ≠ some p' ∨ q ≠ q' ∧ T.at k.st.bs q ≠ some q'
    · rw [ite_eq_left hcc]; exact boxes
    rw [ite_eq_right hcc]
    push Not at hcc
    refine entries_ok fun j hj => ?_
    by_cases hjp : j < (nodeB k.st.bs p).1.size
    swap
    · rw [ite_eq_right hjp]; exact boxCell_ok (hb j hj)
    rw [ite_eq_left hjp]
    rw [(hB p).1] at hjp
    -- one term: nothing for the same node, the difference for a twin
    have one : ∀ a a' : ℕ, a ≤ i → j < (node vals a).size →
        (a ≠ a' → T.at k.st.bs a = some a') →
        (∀ t ∈ (if a = a' then #[] else #[k.dat a j] : Array ℕ).toList, t < k.cells.size) ∧
        ((if a = a' then #[] else #[k.dat a j] : Array ℕ).toList.map (Z T vals)).sum =
          at0 (node vals a) j - at0 (node vals a') j ∧ j < (node vals a').size := by
      intro a a' ha hja hh
      split_ifs with he
      · subst he; simpa using hja
      · have htw := hh he
        rw [h.atB] at htw
        obtain ⟨d1, d2⟩ := h.dat_ok (show a < i + 1 + 0 by omega) (by omega) htw hja
        refine ⟨by simpa using d1, by simpa using d2, ?_⟩
        rw [(atV_some htw).2]; exact hja
    obtain ⟨p1, p2, p3⟩ := one p p' hp hjp hcc.1
    obtain ⟨q1, q2, q3⟩ := one q q' hq (hpq ▸ hjp) hcc.2
    refine sumCell_ok (fun t ht => ?_) (hb j hj).1 ?_
    · rw [Array.toList_append, List.mem_append] at ht
      rcases ht with ht | ht
      · exact (p1 t ht).trans_le (by omega)
      · exact (q1 t ht).trans_le (by omega)
    · rw [Array.toList_append, List.map_append, List.sum_append, p2, q2, hZ j hj]
      have r1 := e1 j
      have r2 := e2 j
      rw [GOp.evalR, at0_zipWith', ite_eq_left ⟨hjp, hpq ▸ hjp⟩] at r1
      rw [GOp.evalR, at0_zipWith', ite_eq_left ⟨p3, q3⟩] at r2
      obtain ⟨r3, r4⟩ := abs_le.1 r1
      obtain ⟨r5, r6⟩ := abs_le.1 r2
      rw [abs_le]; push_cast
      constructor <;> linarith
  · next c c' =>
    replace e1 := e1 rfl
    replace e2 := e2 rfl
    have hc : c ≤ i := hrd c (by simp [reads])
    by_cases hcc : T.at k.st.bs c ≠ some c'
    · rw [ite_eq_left hcc]; exact boxes
    rw [ite_eq_right hcc]
    push Not at hcc
    rw [h.atB] at hcc
    refine entries_ok fun j hj => ?_
    have r1 := e1 j
    have r2 := e2 j
    simp only [GOp.evalR] at r1 r2
    rw [relu_leaky, at0_leaky, ← relu_leaky_one] at r1 r2
    refine lessRelu_ok h hc hcc (hb j hj) ?_
    obtain ⟨r3, r4⟩ := abs_le.1 r1
    obtain ⟨r5, r6⟩ := abs_le.1 r2
    rw [hZ j hj, abs_le]; push_cast
    constructor <;> linarith
  · exact boxes

/-! ### What is known, node by node -/

/-- The difference of one more node from its twin. -/
lemma extendLess_ok (hT : RowsOk T ops) (hO : OpOk ops vals) (hi : i < ops.size)
    (h : KOk T ops vals (i + 1) 0 k) :
    KOk T ops vals (i + 1) 1 (extendLess T ops (frowsOf ops) k i) := by
  have hsize : k.cells.size = D T vals (i + 1) := by rw [h.size, ite_eq_left rfl]
  have hdoff : ∀ s < i + 1 + 1, (k.doff.push k.cells.size).getD s 0 = D T vals s := by
    intro s hs
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, h.doffS]
    split_ifs with hs'
    · rw [Option.getD_some, hsize, hs']
    · have := h.doff s (by omega)
      rwa [Array.getD_eq_getD_getElem?] at this
  unfold extendLess
  dsimp only
  rw [h.atB]
  cases hs : atV T vals (i + 1) with
  | none =>
    refine ⟨h.st, h.off, h.offS, hdoff, by simp [h.doffS], ?_, by simp [h.dboxS], ?_, h.wf, h.ok,
      h.loS, h.lo⟩
    · exact dvals_push h.dboxS h.dbox (by simp [dval, hs, boxA_empty])
    · dsimp only
      rw [hsize]; simp [F, dsz, hs]
  | some s =>
    have hbox := lessBox_ok h hO hi hs
    have hcells := lessCells_ok hT h hO hi hs hbox
    obtain ⟨hlt, hsz⟩ := atV_some hs
    have hds : (dif vals (i + 1) s).size = (node vals (i + 1)).size := by simp [dif, hsz]
    obtain ⟨a1, a2, a3, a4⟩ := append_ok h hcells (l := (lessBox T ops k i s).1)
      (hbox.1.trans hds) (w := fun j => at0 (dif vals (i + 1) s) j)
      (fun j hj => by rw [hsize, Z_dif hs hj, dif_at hsz]) fun j _ => (hbox.2.2 j).1
    refine ⟨h.st, h.off, h.offS, hdoff, by simp [h.doffS], ?_, by simp [h.dboxS], ?_,
      fun n hn => (a2 n hn).1, fun n hn => (a2 n hn).2, a3, a4⟩
    · exact dvals_push h.dboxS h.dbox (by simpa [dval, hs] using hbox)
    · dsimp only
      rw [a1, hsize]; simp [F, dsz, hs]

/-- One more node. -/
lemma extend_ok (hO : OpOk ops vals) (hi : i < ops.size) (h : KOk T ops vals (i + 1) 1 k)
    (sl : Array (List (ℕ × ℚ))) :
    KOk T ops vals (i + 2) 0 (extend T ops (frowsOf ops) sl k i) := by
  have hown := h.st.box (i + 1)
  have hsize : k.cells.size = F T vals (i + 1) := by rw [h.size, ite_eq_right (by omega)]
  have hZ : ∀ j < (node vals (i + 1)).size,
      Z T vals (k.cells.size + j) = at0 (node vals (i + 1)) j := fun j hj => by
    rw [hsize]; exact Z_node hj
  unfold extend
  have hnew : NodeOk (Z T vals) k.cells.size (node vals (i + 1)).size
      (nextCells T ops (frowsOf ops) sl k i) := by
    unfold nextCells
    rw [h.atB]
    cases hs : atV T vals (i + 1) with
    | none => exact cellsOf_ok h hi (hO i hi).1 (hO i hi).2 hZ (sl.getD i [])
    | some s =>
      obtain ⟨hlt, hsz⟩ := atV_some hs
      dsimp only
      rw [hown.1]
      refine entries_ok fun j hj => ?_
      obtain ⟨a1, a2⟩ := h.at_ok (show s < i + 1 by omega) (hsz ▸ hj)
      obtain ⟨b1, b2⟩ := h.dat_ok (show i + 1 < i + 1 + 1 by omega) (by omega) hs hj
      refine sumCell_ok (fun t ht => ?_) (by rw [hZ j hj]; exact (hown.2.2 j).1) ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> omega
      · simp [a2, b2, hZ j hj]
  generalize nextCells T ops (frowsOf ops) sl k i = new at hnew ⊢
  obtain ⟨a1, a2, a3, a4⟩ := append_ok h hnew hown.1 hZ fun j _ => (hown.2.2 j).1
  refine ⟨h.st, fun s hs => ?_, by simp [h.offS], fun s hs => h.doff s (by omega), h.doffS,
    h.dbox, h.dboxS, ?_, fun n hn => (a2 n hn).1, fun n hn => (a2 n hn).2, a3, a4⟩
  · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, h.offS]
    split_ifs with hs'
    · rw [Option.getD_some, hsize, hs']
    · have := h.off s (by omega)
      rwa [Array.getD_eq_getD_getElem?] at this
  · dsimp only
    rw [a1, hsize, ite_eq_left rfl, D_succ]

/-- A property that each node of a list of operations passes on. -/
lemma foldl_nodes {α : Type} (P : ℕ → α → Prop) (f : α → ℕ → α) {a : α} (h0 : P 1 a) :
    ∀ n : ℕ, (∀ i < n, ∀ a, P (i + 1) a → P (i + 2) (f a i)) →
      P (n + 1) ((List.range n).foldl f a)
  | 0, _ => h0
  | n + 1, h => by
    rw [List.range_succ, List.foldl_append]
    exact h n (Nat.lt_succ_self n) _ (foldl_nodes P f h0 n fun i hi => h i (by omega))

lemma knownOf_ok (hT : RowsOk T ops) (hO : OpOk ops vals) {st : State} (hS : Good ops st vals) :
    KOk T ops vals (ops.size + 1) 0 (knownOf T ops (frowsOf ops) st) :=
  foldl_nodes (fun m k => KOk T ops vals m 0 k) _ (start_ok hS) _
    fun _ hi _ h => extend_ok hO hi (extendLess_ok hT hO hi h) _

/-- The state may be replaced by another true one. -/
lemma KOk.with_st (h : KOk T ops vals m d k) {st : State} (hS : Good ops st vals) :
    KOk T ops vals m d { k with st := st } :=
  ⟨hS, h.off, h.offS, h.doff, h.doffS, h.dbox, h.dboxS, h.size, h.wf, h.ok, h.loS, h.lo⟩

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
lemma sweepRanges_mem (h : KOk T ops vals m d k) {o : ℕ} {js : List ℕ} {rs : List (ℕ × ℚ × ℚ)}
    (hr : sweepRanges k.cells o js = some rs) :
    ∀ q ∈ rs, q.1 ∈ js ∧ (q.2.1 : ℝ) ≤ Z T vals (o + q.1) ∧ Z T vals (o + q.1) ≤ q.2.2 := by
  unfold sweepRanges at hr
  obtain ⟨vs, hv, rfl⟩ := Option.map_eq_some_iff.1 hr
  obtain ⟨-, h2⟩ := Sweep.run_le (z := Z T vals)
    (step := fun n => .cell (k.cells.getD n default)) (fun n hn => h.wf n hn) hv
  refine pairUp_mem (Z T vals) o js vs fun i j hj => ?_
  obtain ⟨g1, g2⟩ := pairs_get o js i j hj
  have a1 := h2 _ _ g1 fun n hn => h.ok n hn
  have a2 := h2 _ _ g2 fun n hn => h.ok n hn
  simp only [dotZ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at a1 a2
  push_cast at a1 a2
  constructor
  · simpa using a1
  · simpa using a2

lemma onCores_eq {α β : Type} (f : α → β) (l : List α) : onCores f l = l.map f := by
  unfold onCores
  split
  · rfl
  · exact Par.map_eq _ _ _

/-- **Ranges found by the quick way are true**, for entries with the values `w` from number `o`. -/
lemma rangesOf_mem (h : KOk T ops vals m d k) {o : ℕ} {w : ℕ → ℝ} {js : List ℕ}
    (hw : ∀ j ∈ js, Z T vals (o + j) = w j) {slow : List ℕ → List (ℕ × ℚ × ℚ)}
    (hs : ∀ ch, ∀ q ∈ slow ch, (q.2.1 : ℝ) ≤ w q.1 ∧ w q.1 ≤ q.2.2) :
    ∀ q ∈ rangesOf k.cells o slow js, (q.2.1 : ℝ) ≤ w q.1 ∧ w q.1 ≤ q.2.2 := by
  intro q hq
  unfold rangesOf at hq
  rw [onCores_eq, List.mem_flatten] at hq
  obtain ⟨rs, hrs, hq⟩ := hq
  obtain ⟨ch, hch, rfl⟩ := List.mem_map.1 hrs
  have hch' : ∀ j ∈ ch, j ∈ js := fun j hj => by
    rw [← Par.flatten_chunks (Sweep.together / 2) js]; exact List.mem_flatten.2 ⟨ch, hch, hj⟩
  cases hr : sweepRanges k.cells o ch with
  | none =>
    rw [hr, Option.getD_none] at hq
    exact hs ch q hq
  | some rs =>
    rw [hr, Option.getD_some] at hq
    obtain ⟨h1, h2⟩ := sweepRanges_mem h hr q hq
    rwa [hw _ (hch' _ h1)] at h2

lemma wanted_lt {bs : Boxes} {i : ℕ} : ∀ j ∈ wanted ops bs i, j < (nodeB bs i).1.size := by
  intro j hj
  unfold wanted at hj
  dsimp only at hj
  split_ifs at hj
  · simp at hj
  · exact List.mem_range.1 hj
  · exact List.mem_range.1 (List.mem_of_mem_filter hj)
  · simp at hj

/-- `grouped` only changes the order. -/
lemma mem_grouped {i j : ℕ} {js : List ℕ} (h : j ∈ grouped ops i js) : j ∈ js := by
  unfold grouped at h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (List.mem_mergeSort.1 hp)
  exact hj

/-- The box of a difference narrowed. -/
lemma narrowLess_ok (h : KOk T ops vals (i + 1) 1 k) :
    KOk T ops vals (i + 1) 1 (narrowLess T ops k i) := by
  unfold narrowLess
  rw [h.atB]
  cases hs : atV T vals (i + 1) with
  | none => exact h
  | some s =>
    dsimp only
    have hsz := (atV_some hs).2
    have hnode : node (dvals T vals (i + 1 + 1)) (i + 1) = dif vals (i + 1) s := by
      rw [dvals_node (Nat.lt_succ_self _)]; simp [dval, hs]
    have hrs := rangesOf_mem h (o := k.doff.getD (i + 1) 0)
      (w := fun j => at0 (dif vals (i + 1) s) j)
      (js := grouped ops (i + 1) (wantedLess ops k.st.bs i s))
      (slow := fun _ => []) (fun j hj => by
        replace hj := mem_grouped hj
        have hj' : j < (node vals (i + 1)).size := by
          unfold wantedLess at hj
          dsimp only at hj
          split_ifs at hj
          · rw [← h.sizeB]; exact List.mem_range.1 (List.mem_of_mem_filter hj)
          · simp at hj
        rw [dif_at hsz]
        exact (h.dat_ok (Nat.lt_succ_self _) le_rfl hs hj').2) (by simp)
    have := (foldl_narrow_inv (i + 1) _ (fun q hq => by rw [hnode]; exact hrs q hq) h.dbox).1
    have hsize : ∀ (qs : List (ℕ × ℚ × ℚ)) (bs : Boxes),
        (qs.foldl (fun bs q => narrow bs (i + 1) q.1 q.2) bs).size = bs.size := by
      intro qs
      induction qs with
      | nil => intro bs; rfl
      | cons q qs ih => intro bs; rw [List.foldl_cons, ih]; simp [narrow]
    exact ⟨h.st, h.off, h.offS, h.doff, h.doffS, this, by rw [hsize]; exact h.dboxS, h.size, h.wf,
      h.ok, h.loS, h.lo⟩

/-- **The ranges of the entries of a node are true.** -/
lemma nodeRanges_mem {ar : Arith} (hR : Run ar ops vals) (h : KOk T ops vals (i + 2) 0 k)
    (hi : i + 1 ≤ ops.size) (sl : Array (List (ℕ × ℚ))) :
    ∀ q ∈ nodeRanges ops (tabOf ops) T sl k i,
      (q.2.1 : ℝ) ≤ at0 (node vals (i + 1)) q.1 ∧ at0 (node vals (i + 1)) q.1 ≤ q.2.2 := by
  unfold nodeRanges
  rw [h.atB]
  cases hs : atV T vals (i + 1) with
  | none =>
    exact rangesOf_mem h (o := k.off.getD (i + 1) 0)
      (w := fun j => at0 (node vals (i + 1)) j)
      (js := grouped ops (i + 1) (wanted ops k.st.bs (i + 1)))
      (slow := (·.map fun j => (j, entryRange ops (tabOf ops) k.st sl (i + 1) j)))
      (fun j hj => (h.at_ok (show i + 1 < i + 2 by omega)
        (h.sizeB (i + 1) ▸ wanted_lt j (mem_grouped hj))).2) (fun ch q hq => by
          obtain ⟨j, _, rfl⟩ := List.mem_map.1 hq
          exact entryRange_mem hR h.st sl hi j)
  | some s =>
    intro q hq
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hq
    have h1 := (h.st.box s).2.2 j
    have h2 := (h.dif_box (show i + 1 < i + 2 + 0 by omega) hs).2.2 j
    rw [dif_at (atV_some hs).2] at h2
    push_cast
    constructor <;> linarith

/-- One node of the quick ranges. -/
lemma stepFast_ok {ar : Arith} (hR : Run ar ops vals) (hT : RowsOk T ops)
    (sl : Array (List (ℕ × ℚ))) (hi : i < ops.size) (h : KOk T ops vals (i + 1) 0 k) :
    KOk T ops vals (i + 2) 0 (stepFast ar ops (tabOf ops) (frowsOf ops) T sl k i) := by
  have hO := opOk_of_run hR
  have h1 := extendLess_ok hT hO hi (h.with_st (again_inv hR h.st hi))
  unfold stepFast
  dsimp only
  generalize extendLess T ops (frowsOf ops) _ i = k1 at h1 ⊢
  have h2 := extend_ok hO hi (narrowLess_ok h1) sl
  generalize hk2 : extend T ops (frowsOf ops) sl (narrowLess T ops k1 i) i = k2 at h2 ⊢
  have key : KOk T ops vals (i + 2) 0 { k2 with st := { k2.st with
      bs := (nodeRanges ops (tabOf ops) T sl k2 i).foldl
          (fun bs q => narrow bs (i + 1) q.1 q.2) k2.st.bs } } := by
    refine h2.with_st ?_
    have hrs := nodeRanges_mem hR h2 (by omega) sl
    generalize nodeRanges ops (tabOf ops) T sl k2 i = rs at hrs ⊢
    obtain ⟨a1, a2⟩ := foldl_narrow_inv (i + 1) rs hrs h2.st.box
    exact ⟨a1, h2.st.err, h2.st.line, okAll_of_size h2.st.ok a2, h2.st.soft⟩
  split
  · exact key
  · exact key
  · exact key
  · exact extend_ok hO hi h1 sl

/-- **The boxes found by the quick way hold the values of the nodes**, and so do their cells. -/
theorem rangesFast_ok {ar : Arith} (hR : Run ar ops vals) (hT : RowsOk T ops)
    (sl : Array (List (ℕ × ℚ))) {st : State} (hS : Good ops st vals) :
    KOk T ops vals (ops.size + 1) 0 (rangesFast ar ops (tabOf ops) (frowsOf ops) T sl st) := by
  unfold rangesFast
  split_ifs
  · exact foldl_nodes (fun m k => KOk T ops vals m 0 k) _ (start_ok hS) _
      fun _ hi _ h => stepFast_ok hR hT sl hi h
  · exact knownOf_ok hT (opOk_of_run hR) (ranges_inv hR sl hS)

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
lemma spread_le (h : KOk T ops vals m d k) (hi : i < m) {ss : Array (ℕ × ℕ)}
    (hs : ∀ t ∈ ss.toList, t.1 ≤ i ∧ t.2 < (node vals t.1).size) (pos : ℕ → ℕ → ℕ) {box : ℚ}
    {p : Plane} {B : ℝ} (hb : (box : ℝ) ≤ B) (hp : planeV vals p ≤ B) :
    ∑ t ∈ range (ss.map fun t => k.at t.1 t.2).size,
      (((spread k ss pos box p).1.getD t 0 : ℤ) : ℝ) * Z T vals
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
  rw [foldl_spread pos (fun t => Z T vals ((ss.map fun t => k.at t.1 t.2).getD t 0)) ss.size p.1 _
    (by simp) hc1]
  have h0 : ∑ t ∈ range ss.size, (((Array.replicate ss.size (0 : ℤ)).getD t 0 : ℤ) : ℝ) *
      Z T vals ((ss.map fun t => k.at t.1 t.2).getD t 0) = 0 := sum_eq_zero fun t ht => by
    simp [Array.getD_eq_getD_getElem?, mem_range.1 ht]
  rw [h0, zero_add]
  have hcst := dn_le formBits p.2
  have key : (p.1.map fun t => ((dn formBits t.2.2 : ℤ) : ℝ) *
        Z T vals ((ss.map fun t => k.at t.1 t.2).getD (pos t.1 t.2.1) 0)).sum +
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
      obtain ⟨h3, h6⟩ := h.at_ok (show t.1 < m by omega) h2.2
      have h4 := cost_le (b := formBits) (q := t.2.2) (h.lo _ h3)
      have h5 : (ss.map fun t => k.at t.1 t.2).getD (pos t.1 t.2.1) 0 = k.at t.1 t.2.1 := by
        simp [Array.getD_eq_getD_getElem?, h1]
      simp only [List.map_cons, List.sum_cons, Int.cast_add]
      rw [h5]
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
lemma ownStep_ok (hO : OpOk ops vals) (h : KOk T ops vals (ops.size + 1) 0 k) {os : List Obl}
    {i j : ℕ} (hi : i ≤ ops.size) (hj : j < (node vals i).size) {q : Cell}
    (hq : Both (Z T vals) (k.at i j) q) :
    (ownStep ops k (os.map (laneOf ops)).toArray i j q).Wf (k.at i j) ∧
      ∀ r o, os[r]? = some o → Good ops o.st vals →
        (ownStep ops k (os.map (laneOf ops)).toArray i j q).Ok (k.at i j) (Z T vals) r := by
  obtain ⟨hn, hz⟩ := h.at_ok (show i < ops.size + 1 by omega) hj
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
    rw [hlane r o ho, hz]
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
      rw [h2]
      exact h.at_lt (show ss[p].1 < i + 1 by omega) (by omega) h1.2
    · dsimp only
      rw [hlane r o ho, hz]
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

lemma stepAt_ok (hO : OpOk ops vals) (h : KOk T ops vals (ops.size + 1) 0 k) (os : List Obl)
    (ms : Array (Option (ℕ × ℕ))) {n : ℕ} (hn : n < k.cells.size) :
    (stepAt ops k (os.map (laneOf ops)).toArray ms n).Wf n ∧
      ∀ r o, os[r]? = some o → Good ops o.st vals →
        (stepAt ops k (os.map (laneOf ops)).toArray ms n).Ok n (Z T vals) r := by
  have hq : Both (Z T vals) n (k.cells.getD n default) := ⟨h.wf n hn, h.ok n hn⟩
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
    (h : KOk T Q.ops vals (Q.ops.size + 1) 0 k) {ts : List Todo}
    (ht : together Q (tabOf Q.ops) T k ts = true) :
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
    have hform := (intPlane_le h.lo formBits (ix := k.at) (w := fun s j => at0 (node vals s) j)
      (reads_ok h (Nat.lt_succ_self _) (hr _ ht'))).2
    change _ ≤ 2 ^ formBits * planeV vals (goalPlane Q ts[i].o) at hform
    have ho : (ts.map (·.o))[i]? = some ts[i].o := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some]
    have hf : ((ts.map fun t => goalPlane Q t.o).map (intPlane formBits k.at k.lo))[i]? =
        some (intPlane formBits k.at k.lo (goalPlane Q ts[i].o)) := by
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
        Option.map_some]
    have hst := fun n hn => stepAt_ok (opOk_of_run hR) h (ts.map (·.o)) (marks T Q.ops k ts)
      (n := n) hn
    generalize intPlane formBits k.at k.lo (goalPlane Q ts[i].o) = f at hform hf
    generalize stepAt Q.ops k _ _ = step at hv hst
    obtain ⟨hl, hle⟩ := Sweep.run_le (z := Z T vals) (fun n hn => (hst n hn).1) hv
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
    (h : KOk T Q.ops vals (Q.ops.size + 1) 0 k) {ts : List Todo}
    (ht : todoOk Q (tabOf Q.ops) T k ts = true) :
    ∀ t ∈ ts, Good Q.ops t.o.st vals → Valid Q vals t.o := by
  intro t ht'
  unfold todoOk at ht
  rw [onCores_eq, List.all_map, List.all_eq_true] at ht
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
    allParts ar Q tab frows T retry t st = partsOk ar Q tab frows T retry t st := by
  unfold allParts
  rw [onCores_eq, List.all_map]
  induction t generalizing st with
  | leaf ls => simp [parts]
  | ranges t sl _ => simp [parts]
  | split i j v t0 t1 h0 h1 => rw [parts, partsOk, List.all_append, h0, h1]

/-- What the claims of a tree say together. -/
def Proved (Q : Query) (vals : Array (Array ℝ)) : Prop :=
  Q.any = [] ∧ ∀ k < Q.claims.length,
    dotR (Q.claims.getD k ([], 0)).1 (node vals Q.ops.size) ≤ (Q.claims.getD k ([], 0)).2

/-- **A tree whose leaves and parts pass proves the claims.** -/
theorem tree_ok {ar : Arith} (hR : Run ar Q.ops vals) (hT : RowsOk T Q.ops)
    (hV : ∀ v ∈ Q.any, ¬ GraphProof.Holds v (node vals 0) (node vals Q.ops.size)) :
    ∀ (t : Tree) (st : State) (cuts : List (ℕ × ℕ)) (acc : List Todo) (retry : Bool),
      Good Q.ops st vals →
      (∀ x ∈ todo ar Q t st cuts acc, Good Q.ops x.o.st vals → Valid Q vals x.o) →
      partsOk ar Q (tabOf Q.ops) (frowsOf Q.ops) T retry t st = true → Proved Q vals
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
    · exact tree_ok hR hT hV t0 _ _ _ retry (cutAt_inv hR hS ⟨hb.1, hv⟩) hx hp.1
    · exact tree_ok hR hT hV t1 _ _ _ retry (cutAt_inv hR hS ⟨hv, hb.2⟩)
        (fun x h => hx x (mem_todo_acc t0 _ _ _ x h)) hp.2
  | .ranges t sl, st, _, _, retry, hS, _, hp => by
    rw [partsOk] at hp
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hp
    have hk := rangesFast_ok hR hT sl hS
    rcases hp with ⟨h1, h2⟩ | ⟨-, h2⟩
    · exact tree_ok hR hT hV t _ [] [] false hk.st (todoOk_ok hR hV hk h1) h2
    · rw [Par.all_eq, List.all_eq_true] at h2
      exact obls_sound hR hV (.ranges t sl) st hS h2

lemma treeOk_ok {ar : Arith} (hR : Run ar Q.ops vals) (hT : RowsOk T Q.ops)
    (hV : ∀ v ∈ Q.any, ¬ GraphProof.Holds v (node vals 0) (node vals Q.ops.size)) {t : Tree}
    {st : State} (hS : Good Q.ops st vals)
    (h : treeOk ar Q (tabOf Q.ops) (frowsOf Q.ops) T st t = true) : Proved Q vals := by
  unfold treeOk at h
  rw [allParts_eq, Bool.and_eq_true] at h
  refine tree_ok hR hT hV t st [] [] true hS (fun x hx => ?_) h.2
  have h1 := h.1
  split at h1
  · next he => rw [he] at hx; simp at hx
  · exact todoOk_ok hR hV (knownOf_ok hT (opOk_of_run hR) hS) h1 x hx

/-- **What a passing check says of a run**, exact or not, from an input of the box, if its input and
its output break every claim of `any`. -/
theorem checkWith_sound {ar : Arith} {t : Tree} {ps : List (ℕ × ℕ)} (h : checkWith ar Q t ps = true)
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
    exact treeOk_ok hR (rowsOk_twinsOf ps) hV (forward_good hR hs hx hf h.1.2) h.2

/-- A passing check says that the graph is well formed. -/
lemma wellFormed_of_check {ar : Arith} {t : Tree} {ps : List (ℕ × ℕ)}
    (h : checkWith ar Q t ps = true) :
    wellFormed Q.ops = true := by
  unfold checkWith at h
  dsimp only at h
  cases hf : forward ar Q.ops (tabOf Q.ops) Q.lo Q.hi Q.ops.size with
  | none => simp [hf] at h
  | some s =>
    simp only [hf, Bool.and_eq_true] at h
    exact h.1.1

/-- What a passing check says of a real input of the box that breaks every claim of `any`. -/
lemma check_sound {t : Tree} {ps : List (ℕ × ℕ)} (h : check Q t ps = true) {x : Array ℝ}
    (hx : BoxA Q.lo Q.hi x)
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
theorem sound_all {t : Tree} {ps : List (ℕ × ℕ)} (h : check Q t ps = true) (ha : Q.any = [])
    {x : Array ℝ} (hx : BoxA Q.lo Q.hi x) :
    ∀ cd ∈ Q.claims, dotR cd.1 (gEval Q.ops.toList x) ≤ cd.2 := by
  intro cd hcd
  have := (check_sound h hx (by simp [ha])).2
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hcd
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] using this k hk

/-- **If the check passes, every real input of the box meets at least one of the claims `any`**,
when there are some: `a · x + c · y ≤ d` (`<` for a strict claim). Which one may depend on the
input. -/
theorem sound_any {t : Tree} {ps : List (ℕ × ℕ)} (h : check Q t ps = true) (ha : Q.any ≠ [])
    {x : Array ℝ} (hx : BoxA Q.lo Q.hi x) :
    ∃ v ∈ Q.any, GraphProof.Holds v x (gEval Q.ops.toList x) := by
  by_contra hV
  push Not at hV
  exact ha (check_sound h hx hV).1

/-! ### Nothing is refused for the speed -/

lemma todoOk_of_obls {tab : Array IRows} {ts : List Todo}
    (h : ∀ t ∈ ts, oblOk Q tab t.o = true) : todoOk Q tab T k ts = true := by
  unfold todoOk
  rw [onCores_eq, List.all_map, List.all_eq_true]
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
          partsOk ar Q tab frows T true t st = true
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
    treeOk ar Q tab frows T st t = true := by
  obtain ⟨h1, h2⟩ := tree_of_obls (frows := frows) t st [] [] h (by simp)
  unfold treeOk
  rw [allParts_eq, h2, Bool.and_true]
  split
  · rfl
  · exact todoOk_of_obls h1

/-- **Every proof that the check with one bound at a time accepts passes.** -/
theorem checkWith_of_checkWith {ar : Arith} {t : Tree} {ps : List (ℕ × ℕ)}
    (h : GraphProof.checkWith ar Q t = true) :
    checkWith ar Q t ps = true := by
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
theorem check_of_check {t : Tree} {ps : List (ℕ × ℕ)} (h : GraphProof.check Q t = true) :
    check Q t ps = true :=
  checkWith_of_checkWith h

/-! ### Several queries on the same box -/

/-- What `partsOk` is for, for one run: from each `ranges` on, if the state is true of the run, the
claims are proved. -/
def PartsV (ar : Arith) (Q : Query) (vals : Array (Array ℝ)) : Tree → State → Prop
  | .leaf _, _ => True
  | .split i j v t0 t1, st =>
    PartsV ar Q vals t0 (cutAt ar Q.ops i j (at0 (nodeB st.bs i).1 j, v) st) ∧
      PartsV ar Q vals t1 (cutAt ar Q.ops i j (v, at0 (nodeB st.bs i).2 j) st)
  | .ranges _ _, st => Good Q.ops st vals → Proved Q vals

/-- `tree_ok` for `PartsV`. -/
lemma treeV_ok {ar : Arith} (hR : Run ar Q.ops vals) :
    ∀ (t : Tree) (st : State) (cuts : List (ℕ × ℕ)) (acc : List Todo), Good Q.ops st vals →
      (∀ x ∈ todo ar Q t st cuts acc, Good Q.ops x.o.st vals → Valid Q vals x.o) →
      PartsV ar Q vals t st → Proved Q vals
  | .leaf ls, st, cuts, acc, hS, hx, _ => by
    rw [todo, GraphProof.obls] at hx
    split_ifs at hx with ha
    · refine ⟨List.isEmpty_iff.1 ha, fun c hc => ?_⟩
      exact hx ⟨⟨st, some c, ls.getD c {}⟩, cuts⟩ (List.mem_append_left _ (List.mem_map.2
        ⟨_, List.mem_map.2 ⟨c, List.mem_range.2 hc, rfl⟩, rfl⟩)) hS
    · exact (hx ⟨⟨st, none, ls.getD 0 {}⟩, cuts⟩ (by simp) hS).elim
  | .split i j v t0 t1, st, cuts, acc, hS, hx, hp => by
    rw [todo] at hx
    have hb := (hS.box i).2.2 j
    rcases le_total (at0 (node vals i) j) (v : ℝ) with hv | hv
    · exact treeV_ok hR t0 _ _ _ (cutAt_inv hR hS ⟨hb.1, hv⟩) hx hp.1
    · exact treeV_ok hR t1 _ _ _ (cutAt_inv hR hS ⟨hv, hb.2⟩)
        (fun x h => hx x (mem_todo_acc t0 _ _ _ x h)) hp.2
  | .ranges t sl, st, _, _, hS, _, hp => hp hS

lemma partsV_of_ok {ar : Arith} (hR : Run ar Q.ops vals) (hT : RowsOk T Q.ops)
    (hV : ∀ v ∈ Q.any, ¬ GraphProof.Holds v (node vals 0) (node vals Q.ops.size)) {retry : Bool} :
    ∀ (t : Tree) (st : State),
      partsOk ar Q (tabOf Q.ops) (frowsOf Q.ops) T retry t st = true → PartsV ar Q vals t st
  | .leaf _, _, _ => trivial
  | .split i j v t0 t1, st, h => by
    rw [partsOk, Bool.and_eq_true] at h
    exact ⟨partsV_of_ok hR hT hV t0 _ h.1, partsV_of_ok hR hT hV t1 _ h.2⟩
  | .ranges t sl, st, h => fun hS =>
    tree_ok hR hT hV (.ranges t sl) st [] [] retry hS (by simp [todo]) h

lemma sameSplit_mem {i j : ℕ} {v : ℚ} : ∀ (qs : List Job) (q : Job), q ∈ qs →
    (∃ t0 t1, q.2 = .split i j v t0 t1 ∧ (q.1, t0, t1) ∈ (sameSplit i j v qs).1) ∨
      q ∈ (sameSplit i j v qs).2
  | [], q, h => by simp at h
  | (Q, t) :: qs, q, h => by
    have ih := sameSplit_mem (i := i) (j := j) (v := v) qs
    have other : ∀ r : List Job, q ∈ (Q, t) :: qs → (q ∈ qs → q ∈ r) →
        q ∈ (Q, t) :: r := fun r h hr => by
      rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hr h)
    cases t with
    | split i' j' v' t0 t1 =>
      simp only [sameSplit]
      split_ifs with hc
      · obtain ⟨rfl, rfl, rfl⟩ := hc
        rcases List.mem_cons.1 h with rfl | h
        · exact Or.inl ⟨t0, t1, rfl, List.mem_cons_self ..⟩
        · exact (ih q h).imp (fun ⟨a, b, c, d⟩ => ⟨a, b, c, List.mem_cons_of_mem _ d⟩) id
      · rcases List.mem_cons.1 h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact (ih q h).imp id fun h => List.mem_cons_of_mem _ h
    | leaf ls =>
      simp only [sameSplit]
      rcases List.mem_cons.1 h with rfl | h
      · exact Or.inr (List.mem_cons_self ..)
      · exact (ih q h).imp id fun h => List.mem_cons_of_mem _ h
    | ranges t sl =>
      simp only [sameSplit]
      rcases List.mem_cons.1 h with rfl | h
      · exact Or.inr (List.mem_cons_self ..)
      · exact (ih q h).imp id fun h => List.mem_cons_of_mem _ h

/-- The jobs of `sameSplit` come from the list. -/
lemma sameSplit_from {i j : ℕ} {v : ℚ} : ∀ (qs : List Job),
    (∀ q ∈ (sameSplit i j v qs).1, ∃ p ∈ qs, p.1 = q.1) ∧ ∀ q ∈ (sameSplit i j v qs).2, q ∈ qs
  | [] => by simp [sameSplit]
  | (Q, t) :: qs => by
    obtain ⟨h1, h2⟩ := sameSplit_from (i := i) (j := j) (v := v) qs
    have h1' : ∀ q ∈ (sameSplit i j v qs).1, ∃ p ∈ (Q, t) :: qs, p.1 = q.1 := fun q hq => by
      obtain ⟨p, hp, e⟩ := h1 q hq; exact ⟨p, List.mem_cons_of_mem _ hp, e⟩
    have h2' : ∀ q ∈ (Q, t) :: (sameSplit i j v qs).2, q ∈ (Q, t) :: qs := fun q hq => by
      rcases List.mem_cons.1 hq with rfl | hq
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (h2 q hq)
    cases t with
    | split i' j' v' t0 t1 =>
      simp only [sameSplit]
      split_ifs with hc
      · refine ⟨fun q hq => ?_, fun q hq => List.mem_cons_of_mem _ (h2 q hq)⟩
        rcases List.mem_cons.1 hq with rfl | hq
        · exact ⟨_, List.mem_cons_self .., rfl⟩
        · exact h1' q hq
      · exact ⟨h1', h2'⟩
    | leaf ls => exact ⟨h1', h2'⟩
    | ranges t sl => exact ⟨h1', h2'⟩

/-- The jobs of `sameSplit` had this split. -/
lemma sameSplit_back {i j : ℕ} {v : ℚ} : ∀ (qs : List Job), ∀ q ∈ (sameSplit i j v qs).1,
    (q.1, Tree.split i j v q.2.1 q.2.2) ∈ qs
  | [], q, h => by simp [sameSplit] at h
  | (Q, t) :: qs, q, h => by
    have ih := sameSplit_back (i := i) (j := j) (v := v) qs
    cases t with
    | split i' j' v' t0 t1 =>
      simp only [sameSplit] at h
      split_ifs at h with hc
      · obtain ⟨rfl, rfl, rfl⟩ := hc
        rcases List.mem_cons.1 h with rfl | h
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih q h)
      · exact List.mem_cons_of_mem _ (ih q h)
    | leaf ls => exact List.mem_cons_of_mem _ (ih q h)
    | ranges t sl => exact List.mem_cons_of_mem _ (ih q h)

/-- **What the parts of the jobs show, together, is what each job needs**, for the queries of a
property `B`. -/
lemma jobsOf_ok {ar : Arith} {ops : Array GOp} (B : Query → Prop) : ∀ (n : ℕ) (st : State)
    (qs : List Job) (acc : List (State × List Job)), (∀ q ∈ qs, q.1.ops = ops) →
      (∀ p ∈ jobsOf ar ops n st qs acc, ∀ q ∈ p.2, B q.1 → PartsV ar q.1 vals q.2 p.1) →
        (∀ q ∈ qs, B q.1 → PartsV ar q.1 vals q.2 st) ∧
          ∀ p ∈ acc, ∀ q ∈ p.2, B q.1 → PartsV ar q.1 vals q.2 p.1
  | 0, st, qs, acc, _, h => by
    rw [jobsOf] at h
    exact ⟨fun q hq => h (st, [q]) (List.mem_append_left _ (List.mem_map.2 ⟨q, hq, rfl⟩)) q
      (by simp), fun p hp => h p (List.mem_append_right _ hp)⟩
  | n + 1, st, [], acc, _, h => by rw [jobsOf] at h; exact ⟨by simp, h⟩
  | n + 1, st, (Q, t) :: qs, acc, ho, h => by
    have ho' : ∀ q ∈ qs, q.1.ops = ops := fun q hq => ho q (List.mem_cons_of_mem _ hq)
    cases t with
    | leaf ls =>
      simp only [jobsOf] at h
      obtain ⟨h1, h2⟩ := jobsOf_ok B n st qs acc ho' h
      refine ⟨fun q hq => ?_, h2⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact fun _ => trivial
      · exact h1 q hq
    | ranges t sl =>
      simp only [jobsOf] at h
      rw [List.partition_eq_filter_filter] at h
      obtain ⟨h1, h2⟩ := jobsOf_ok B n st _ acc
        (fun q hq => ho' q (List.mem_of_mem_filter hq)) fun p hp => h p (List.mem_cons_of_mem _ hp)
      have h0 := h _ (List.mem_cons_self ..)
      refine ⟨fun q hq => ?_, h2⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact h0 _ (List.mem_cons_self ..)
      · by_cases hc : (sl.isEmpty && startsPlain q.2) = true
        · exact h0 q (List.mem_cons_of_mem _ (List.mem_filter.2 ⟨hq, hc⟩))
        · refine h1 q (List.mem_filter.2 ⟨hq, ?_⟩)
          change (!(sl.isEmpty && startsPlain q.2)) = true
          rw [Bool.not_eq_true _ |>.mp hc]; rfl
    | split i j v t0 t1 =>
      simp only [jobsOf] at h
      obtain ⟨from1, from2⟩ := sameSplit_from (i := i) (j := j) (v := v) qs
      have hops : ∀ q ∈ (sameSplit i j v qs).1, q.1.ops = ops := fun q hq => by
        obtain ⟨p, hp, e⟩ := from1 q hq; rw [← e]; exact ho' p hp
      have hQ : Q.ops = ops := ho (Q, _) (List.mem_cons_self ..)
      obtain ⟨a1, a2⟩ := jobsOf_ok B n _ _ _ (fun q hq => by
        rcases List.mem_cons.1 hq with rfl | hq
        · exact hQ
        · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
          exact hops q' hq') h
      obtain ⟨b1, b2⟩ := jobsOf_ok B n _ _ _ (fun q hq => by
        rcases List.mem_cons.1 hq with rfl | hq
        · exact hQ
        · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
          exact hops q' hq') a2
      obtain ⟨c1, c2⟩ := jobsOf_ok B n _ _ _ (fun q hq => ho' q (from2 q hq)) b2
      refine ⟨fun q hq hB => ?_, c2⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · have x0 := a1 (Q, t0) (List.mem_cons_self ..) hB
        have x1 := b1 (Q, t1) (List.mem_cons_self ..) hB
        rw [← hQ] at x0 x1
        exact ⟨x0, x1⟩
      · rcases sameSplit_mem (i := i) (j := j) (v := v) qs q hq with ⟨s0, s1, e, hm⟩ | hm
        · have x0 := a1 (q.1, s0) (List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, hm, rfl⟩)) hB
          have x1 := b1 (q.1, s1) (List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, hm, rfl⟩)) hB
          rw [← ho' q hq] at x0 x1
          rw [e]
          exact ⟨x0, x1⟩
        · exact c1 q hm hB

/-- The parts of the jobs are on the same network. -/
lemma jobsOf_ops {ar : Arith} {ops : Array GOp} : ∀ (n : ℕ) (st : State) (qs : List Job)
    (acc : List (State × List Job)), (∀ q ∈ qs, q.1.ops = ops) →
      (∀ p ∈ acc, ∀ q ∈ p.2, q.1.ops = ops) →
        ∀ p ∈ jobsOf ar ops n st qs acc, ∀ q ∈ p.2, q.1.ops = ops
  | 0, st, qs, acc, ho, ha => by
    rw [jobsOf]
    intro p hp q hq
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
      rw [List.mem_singleton.1 hq]; exact ho r hr
    · exact ha p hp q hq
  | n + 1, st, [], acc, _, ha => by rw [jobsOf]; exact ha
  | n + 1, st, (Q, t) :: qs, acc, ho, ha => by
    have ho' : ∀ q ∈ qs, q.1.ops = ops := fun q hq => ho q (List.mem_cons_of_mem _ hq)
    have hQ : Q.ops = ops := ho (Q, _) (List.mem_cons_self ..)
    cases t with
    | leaf ls => simp only [jobsOf]; exact jobsOf_ops n st qs acc ho' ha
    | ranges t sl =>
      simp only [jobsOf]
      rw [List.partition_eq_filter_filter]
      intro p hp q hq
      rcases List.mem_cons.1 hp with rfl | hp
      · rcases List.mem_cons.1 hq with rfl | hq
        · exact hQ
        · exact ho' q (List.mem_of_mem_filter hq)
      · exact jobsOf_ops n st _ acc (fun q hq => ho' q (List.mem_of_mem_filter hq)) ha p hp q hq
    | split i j v t0 t1 =>
      simp only [jobsOf]
      obtain ⟨from1, from2⟩ := sameSplit_from (i := i) (j := j) (v := v) qs
      have hops : ∀ q ∈ (sameSplit i j v qs).1, q.1.ops = ops := fun q hq => by
        obtain ⟨p, hp, e⟩ := from1 q hq; rw [← e]; exact ho' p hp
      refine jobsOf_ops n _ _ _ (fun q hq => ?_) (jobsOf_ops n _ _ _ (fun q hq => ?_)
        (jobsOf_ops n _ _ _ (fun q hq => ho' q (from2 q hq)) ha))
      all_goals
        rcases List.mem_cons.1 hq with rfl | hq
        · exact hQ
        · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
          exact hops q' hq'

/-- **Jobs checked together are what each needs.** -/
lemma jobOk_ok {ar : Arith} {ops : Array GOp} (hR : Run ar ops vals) (hT : RowsOk T ops)
    {st : State} {qs : List Job} (ho : ∀ q ∈ qs, q.1.ops = ops)
    (h : jobOk ar ops (tabOf ops) (frowsOf ops) T st qs = true) :
    ∀ q ∈ qs, (∀ v ∈ q.1.any, ¬ GraphProof.Holds v (node vals 0) (node vals ops.size)) →
      PartsV ar q.1 vals q.2 st := by
  intro q hq hV
  have h1 := List.all_eq_true.1 h q hq
  obtain ⟨Q, t⟩ := q
  obtain rfl : Q.ops = ops := ho _ hq
  dsimp only at h1 hV ⊢
  split at h1
  · next t sl =>
    split_ifs at h1 with hs
    · intro hS
      have hk := rangesFast_ok hR hT #[] hS
      rw [Bool.or_eq_true, Bool.and_eq_true] at h1
      rcases h1 with ⟨h2, h3⟩ | h2
      · exact tree_ok hR hT hV t _ [] [] false hk.st (todoOk_ok hR hV hk h2) h3
      · rw [Par.all_eq, List.all_eq_true] at h2
        exact obls_sound hR hV (.ranges t sl) st hS h2
    · exact partsV_of_ok hR hT hV _ _ h1
  · exact partsV_of_ok hR hT hV _ _ h1

/-- **If the check of several queries passes, each of them is right**: every real input of the box
meets at least one of the claims `any` of each query that has some. -/
theorem jobsOk_sound {ops : Array GOp} {ps : List (ℕ × ℕ)} (hw : wellFormed ops = true)
    {qs : List Job} {lo hi : Array ℚ} (ho : ∀ q ∈ qs, q.1.ops = ops ∧ q.1.lo = lo ∧ q.1.hi = hi)
    (h : jobsOk exactA ops (tabOf ops) (frowsOf ops) (twinsOf ops ps) qs = true) {x : Array ℝ}
    (hx : BoxA lo hi x) :
    ∀ q ∈ qs, q.1.any ≠ [] → ∃ v ∈ q.1.any, GraphProof.Holds v x (gEval ops.toList x) := by
  intro q hq ha
  by_contra hV
  push Not at hV
  have hf := foldl_node ops.toList #[x]
  have h0 : node (gRun ops.toList x) 0 = x := (hf.2 0 (by simp)).trans (by simp [node])
  have hn : gEval ops.toList x = node (gRun ops.toList x) ops.size := by simp [gEval]
  have hR := run_gRun hw x
  have hs : (gRun ops.toList x).size ≤ ops.size + 1 := by
    have := hf.1
    simp only [gRun]
    rw [this]; simp [Nat.add_comm]
  rw [hn] at hV
  nth_rewrite 1 [← h0] at hV
  rw [← h0] at hx
  generalize gRun ops.toList x = vals at hx hV hR hs
  cases qs with
  | nil => simp at hq
  | cons q0 qs =>
    obtain ⟨o1, o2, o3⟩ := ho q0 (List.mem_cons_self ..)
    rw [jobsOk, o2, o3] at h
    cases hfw : forward exactA ops (tabOf ops) lo hi ops.size with
    | none => simp [hfw] at h
    | some st =>
      simp only [hfw, Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      have hS := forward_good hR hs hx hfw h1
      have hT := rowsOk_twinsOf (ops := ops) ps
      rw [onCores_eq, List.all_map, List.all_eq_true] at h3
      have hops := fun q hq => (ho q hq).1
      -- a job whose claims may hold needs nothing here
      obtain ⟨h4, -⟩ := jobsOf_ok (ar := exactA) (vals := vals)
        (fun Q => ∀ v ∈ Q.any, ¬ GraphProof.Holds v (node vals 0) (node vals ops.size)) _ st
        (q0 :: qs) [] hops fun p hp r hr hB => jobOk_ok hR hT
          (jobsOf_ops _ st (q0 :: qs) [] hops (by simp) p hp) (h3 p hp) r hr hB
      have h5 := h4 q hq hV
      obtain ⟨Q, t⟩ := q
      obtain rfl : Q.ops = ops := hops _ hq
      refine ha (treeV_ok hR t st [] [] hS (fun y hy => ?_) h5).1
      have h6 := List.all_eq_true.1 h2 _ hq
      dsimp only at h6
      split at h6
      · next he => rw [he] at hy; simp at hy
      · exact todoOk_ok hR hV (knownOf_ok hT (opOk_of_run hR) hS) h6 y hy

/-- Every leaf of a job passes one by one, from the state `st`. -/
def SlowOk (ar : Arith) (tab : Array IRows) (st : State) (q : Job) : Prop :=
  ∀ o ∈ GraphProof.obls ar q.1 tab st q.2, oblOk q.1 tab o = true

lemma jobsOf_slow {ar : Arith} {ops : Array GOp} {tab : Array IRows} : ∀ (n : ℕ) (st : State)
    (qs : List Job) (acc : List (State × List Job)),
      (∀ q ∈ qs, q.1.ops = ops ∧ SlowOk ar tab st q) →
      (∀ p ∈ acc, ∀ q ∈ p.2, SlowOk ar tab p.1 q) →
        ∀ p ∈ jobsOf ar ops n st qs acc, ∀ q ∈ p.2, SlowOk ar tab p.1 q
  | 0, st, qs, acc, ho, ha => by
    rw [jobsOf]
    intro p hp q hq
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
      rw [List.mem_singleton.1 hq]; exact (ho r hr).2
    · exact ha p hp q hq
  | n + 1, st, [], acc, _, ha => by rw [jobsOf]; exact ha
  | n + 1, st, (Q, t) :: qs, acc, ho, ha => by
    have ho' : ∀ q ∈ qs, q.1.ops = ops ∧ SlowOk ar tab st q :=
      fun q hq => ho q (List.mem_cons_of_mem _ hq)
    obtain ⟨hQ, hs⟩ := ho (Q, _) (List.mem_cons_self ..)
    cases t with
    | leaf ls => simp only [jobsOf]; exact jobsOf_slow n st qs acc ho' ha
    | ranges t sl =>
      simp only [jobsOf]
      rw [List.partition_eq_filter_filter]
      intro p hp q hq
      rcases List.mem_cons.1 hp with rfl | hp
      · rcases List.mem_cons.1 hq with rfl | hq
        · exact hs
        · exact (ho' q (List.mem_of_mem_filter hq)).2
      · exact jobsOf_slow n st _ acc (fun q hq => ho' q (List.mem_of_mem_filter hq)) ha p hp q hq
    | split i j v t0 t1 =>
      simp only [jobsOf]
      -- the two halves of a job with this split
      have half : ∀ (Q : Query) (t0 t1 : Tree), Q.ops = ops →
          SlowOk ar tab st (Q, .split i j v t0 t1) →
          SlowOk ar tab (cutAt ar ops i j (at0 (nodeB st.bs i).1 j, v) st) (Q, t0) ∧
            SlowOk ar tab (cutAt ar ops i j (v, at0 (nodeB st.bs i).2 j) st) (Q, t1) := by
        intro Q t0 t1 h1 h2
        unfold SlowOk at h2 ⊢
        dsimp only at h2 ⊢
        rw [GraphProof.obls, h1] at h2
        exact ⟨fun o ho => h2 o (List.mem_append_left _ ho),
          fun o ho => h2 o (List.mem_append_right _ ho)⟩
      obtain ⟨-, from2⟩ := sameSplit_from (i := i) (j := j) (v := v) qs
      have both : ∀ q ∈ (sameSplit i j v qs).1, q.1.ops = ops ∧
          SlowOk ar tab st (q.1, .split i j v q.2.1 q.2.2) := fun q hq => by
        have := ho' _ (sameSplit_back qs q hq); exact this
      refine jobsOf_slow n _ _ _ (fun q hq => ?_) (jobsOf_slow n _ _ _ (fun q hq => ?_)
        (jobsOf_slow n _ _ _ (fun q hq => ho' q (from2 q hq)) ha))
      · rcases List.mem_cons.1 hq with rfl | hq
        · exact ⟨hQ, (half Q t0 t1 hQ hs).1⟩
        · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
          obtain ⟨g1, g2⟩ := both q' hq'
          exact ⟨g1, (half _ _ _ g1 g2).1⟩
      · rcases List.mem_cons.1 hq with rfl | hq
        · exact ⟨hQ, (half Q t0 t1 hQ hs).2⟩
        · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
          obtain ⟨g1, g2⟩ := both q' hq'
          exact ⟨g1, (half _ _ _ g1 g2).2⟩

/-- **Several queries together: every proof that the check with one bound at a time accepts
passes.** -/
theorem jobsOk_of_check {ops : Array GOp} {T : Twins} {qs : List Job} {lo hi : Array ℚ}
    (ho : ∀ q ∈ qs, q.1.ops = ops ∧ q.1.lo = lo ∧ q.1.hi = hi)
    (h : ∀ q ∈ qs, GraphProof.check q.1 q.2 = true) :
    jobsOk exactA ops (tabOf ops) (frowsOf ops) T qs = true := by
  cases qs with
  | nil => rfl
  | cons q0 qs =>
    obtain ⟨o1, o2, o3⟩ := ho q0 (List.mem_cons_self ..)
    -- what each check says, from the common state
    have key : ∃ st, forward exactA ops (tabOf ops) lo hi ops.size = some st ∧
        ops.all (·.fits st.bs) = true ∧ ∀ q ∈ q0 :: qs, SlowOk exactA (tabOf ops) st q := by
      have one : ∀ q ∈ q0 :: qs, ∃ st, forward exactA ops (tabOf ops) lo hi ops.size = some st ∧
          ops.all (·.fits st.bs) = true ∧ SlowOk exactA (tabOf ops) st q := fun q hq => by
        obtain ⟨p1, p2, p3⟩ := ho q hq
        have h1 := h q hq
        unfold GraphProof.check GraphProof.checkWith at h1
        dsimp only at h1
        rw [p1, p2, p3] at h1
        cases hf : forward exactA ops (tabOf ops) lo hi ops.size with
        | none => simp [hf] at h1
        | some s =>
          simp only [hf, Bool.and_eq_true, Par.all_eq, Par.map_eq, List.all_map, List.all_eq_true,
            Function.comp_apply, id_eq] at h1
          refine ⟨s, rfl, h1.1.2, fun o ho => ?_⟩
          obtain ⟨p, hp, ho'⟩ := mem_obls_parts _ s o ho
          exact h1.2 p hp o ho'
      obtain ⟨st, h1, h2, -⟩ := one q0 (List.mem_cons_self ..)
      refine ⟨st, h1, h2, fun q hq => ?_⟩
      obtain ⟨st', h1', -, h3⟩ := one q hq
      rw [h1] at h1'
      obtain rfl := Option.some.inj h1'
      exact h3
    obtain ⟨st, h1, h2, h3⟩ := key
    rw [jobsOk, o2, o3, h1]
    dsimp only
    rw [h2, Bool.true_and, Bool.and_eq_true]
    constructor
    · refine List.all_eq_true.2 fun q hq => ?_
      have := (tree_of_obls (T := T) (frows := frowsOf ops) q.2 st [] [] (h3 q hq) (by simp)).1
      split
      · rfl
      · exact todoOk_of_obls this
    · rw [onCores_eq, List.all_map, List.all_eq_true]
      intro p hp
      refine List.all_eq_true.2 fun q hq => ?_
      have hs := jobsOf_slow _ st (q0 :: qs) [] (fun q hq => ⟨(ho q hq).1, h3 q hq⟩) (by simp) p
        hp q hq
      have hall := (tree_of_obls (T := T) (frows := frowsOf ops) q.2 p.1 [] [] hs (by simp)).2
      obtain ⟨Q, t⟩ := q
      cases t with
      | ranges t sl =>
        dsimp only
        split_ifs
        · rw [Bool.or_eq_true]
          exact Or.inr (by rw [Par.all_eq, List.all_eq_true]; exact hs)
        · exact hall
      | leaf ls => exact hall
      | split i j v t0 t1 => exact hall

end GraphFast

end NeuralNet

end Englib
