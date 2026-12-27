/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Control.NeuralLoop.Defs
public import Englib.Core.NeuralNet.GraphFast

/-!
# A plant steered by a neural network, at every time

A neural network reads the state of a plant and gives its command. This module proves that the state
stays in a region **at every step**, although the plant is disturbed, the command is not applied
exactly and the state is measured with errors.

**The loop.** `x⁺ = A x + B (u + v) + w + c` with `u = net(x + e)`. Only bounds of the disturbance
`w`, of the error `v` of the command and of the error `e` of the measure are known: at each step
they may take any value within them.

**The method.** A step of the loop is itself a network graph, with `(z, w, v, e)` as its input
(`NeuralLoop.ops`): so `Englib.Core.NeuralNet.GraphProof` proves that a region goes into another
one.
The regions are boxes in coordinates `z`, with `x = T z`: a box in the states themselves is hardly
ever kept. A chain of regions, each going into the next and the last one into itself, bounds the
whole motion: how it shrinks, then where it stays for ever.

## Main definitions

* `NeuralLoop.Next`: `x'` may be the state after `x`.
* `NeuralLoop.In`: a state is in a region.

## Main statements

* `NeuralLoop.step_mem`: a passing proof takes the states of a region into the next one.
* `NeuralLoop.stays`: **from the first region, the state is in the region number `min t N` at every
  time `t`**, whatever the disturbances and errors within their bounds.
* `NeuralLoop.limits`: every limit holds at every time.

## Implementation notes

The plant is linear, and the network is evaluated over the real numbers: the rounding of its
computation goes into `v`. Nothing is said between two sampling times. For a plant given by a
formula, see `Englib.Control.NeuralLoop.Plant`; for a differential equation, at every real time,
`Englib.Control.NeuralLoop.Flow`.

## Tags

neural network controller, closed loop, invariant set, reachability, disturbance rejection

## Summary

- Contents: a linear plant steered by a neural network, with bounded disturbances, command errors
  and measurement errors
- Results: with a chain of regions proved step by step, **the state stays in them at every time**,
  and every limit on the state holds

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

namespace Englib

namespace Control

namespace NeuralLoop

open Finset NeuralNet
open NeuralNet.GraphProof (sdotR_eq rowL_eq dotR rowL at0_out node_push foldl_node)

/-! ### Vectors -/

/-- The vector of the first `n` values of `f`. -/
noncomputable def vec (n : ℕ) (f : ℕ → ℝ) : Array ℝ := (Array.range n).map f

lemma vec_size (n : ℕ) (f : ℕ → ℝ) : (vec n f).size = n := by simp [vec]

lemma at0_vec (n : ℕ) (f : ℕ → ℝ) (j : ℕ) : at0 (vec n f) j = if j < n then f j else 0 :=
  at0_rangeMap n f j

lemma at0_append {α : Type} [Zero α] (a b : Array α) (j : ℕ) :
    at0 (a ++ b) j = if j < a.size then at0 a j else at0 b (j - a.size) := by
  simp only [at0, Array.getD_eq_getD_getElem?, Array.getElem?_append]
  split_ifs <;> rfl

lemma boxA_append {l₁ u₁ l₂ u₂ : Array ℚ} {x₁ x₂ : Array ℝ} (h₁ : BoxA l₁ u₁ x₁)
    (h₂ : BoxA l₂ u₂ x₂) : BoxA (l₁ ++ l₂) (u₁ ++ u₂) (x₁ ++ x₂) := by
  obtain ⟨a1, a2, a3⟩ := h₁
  obtain ⟨b1, b2, b3⟩ := h₂
  refine ⟨by simp [a1, b1], by simp [a2, b2], fun j => ?_⟩
  rw [at0_append, at0_append, at0_append, a1, a2]
  split_ifs
  · exact a3 j
  · exact b3 _

lemma boxA_vec {n : ℕ} {l u : ℕ → ℚ} {f : ℕ → ℝ} (h : ∀ j < n, (l j : ℝ) ≤ f j ∧ f j ≤ u j) :
    BoxA ((Array.range n).map l) ((Array.range n).map u) (vec n f) := by
  refine ⟨by simp [vec_size], by simp [vec_size], fun j => ?_⟩
  rw [at0_rangeMap, at0_rangeMap, at0_vec]
  split_ifs with hj
  · exact h j hj
  · simp

/-- The value of a row of `k` entries. -/
lemma sum_rowOf (o k : ℕ) (f : ℕ → ℚ) (x : Array ℝ) :
    ((rowOf o k f).map fun p => (p.2 : ℝ) * at0 x p.1).sum =
      ∑ j ∈ range k, (f j : ℝ) * at0 x (o + j) := by
  unfold rowOf
  rw [List.map_map]
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

lemma mulE_cast (n : ℕ) (M N : ℕ → ℕ → ℚ) (i j : ℕ) :
    (mulE n M N i j : ℝ) = ∑ k ∈ range n, (M i k : ℝ) * N k j := by
  unfold mulE
  rw [rsum_cast]
  exact sum_congr rfl fun k _ => by push_cast; rfl

/-! ### The loop -/

/-- **`x'` may be the state after `x`**: for some disturbance `w`, some error `v` of the command and
some error `e` of the measure, within their bounds. -/
def Next (L : Loop) (x x' : Array ℝ) : Prop :=
  x'.size = L.n ∧ ∃ w v e : ℕ → ℝ, (∀ i < L.n, |w i| ≤ at0 L.W i) ∧ (∀ j < L.m, |v j| ≤ at0 L.V j) ∧
    (∀ i < L.n, |e i| ≤ at0 L.E i) ∧ ∀ i < L.n, at0 x' i =
      ∑ j ∈ range L.n, (ent L.A i j : ℝ) * at0 x j +
        ∑ j ∈ range L.m, (ent L.B i j : ℝ) *
          (at0 (gEval L.net.toList (vec L.n fun i => at0 x i + e i)) j + v j) +
        w i + (at0 L.c i : ℚ)

/-- **The state `x` is in the region `S`**: `x = T z` with `z` in the box `S`. -/
def In (L : Frame) (S : Region) (x : Array ℝ) : Prop :=
  x.size = L.n ∧ ∃ z : ℕ → ℝ, (∀ j < L.n, ((at0 S.1 j : ℚ) : ℝ) ≤ z j ∧ z j ≤ (at0 S.2 j : ℚ)) ∧
    ∀ i < L.n, at0 x i = ∑ j ∈ range L.n, (ent L.T i j : ℝ) * z j

/-! ### The loop as a graph -/

/-- The run of the shifted controller, after the nodes `inp` and `y`, is that of the controller. -/
lemma run_shift (net : List GOp) : ∀ (vals vals' : Array (Array ℝ)), vals'.size = vals.size + 1 →
    (∀ i, node vals' (i + 1) = node vals i) →
      let r := net.foldl (fun vs op => vs.push (op.evalR vs)) vals
      let r' := (net.map shift).foldl (fun vs op => vs.push (op.evalR vs)) vals'
      r'.size = r.size + 1 ∧ (∀ i, node r' (i + 1) = node r i) ∧ node r' 0 = node vals' 0 := by
  induction net with
  | nil => exact fun _ _ h1 h2 => ⟨h1, h2, rfl⟩
  | cons op net ih =>
    intro vals vals' h1 h2
    have he : (shift op).evalR vals' = op.evalR vals := by
      cases op <;> simp only [shift, GOp.evalR, h2]
    simp only [List.map_cons, List.foldl_cons, he]
    obtain ⟨g1, g2, g3⟩ := ih (vals.push (op.evalR vals)) (vals'.push (op.evalR vals))
      (by simp [h1]) fun i => by
        rw [node_push, node_push, h1]
        by_cases hi : i = vals.size
        · simp [hi]
        · rw [ite_eq_right hi, ite_eq_right (by omega), h2]
    refine ⟨g1, g2, g3.trans ?_⟩
    rw [node_push, ite_eq_right (by omega)]

/-- The input of the graph: `(z, w, v, e)`. -/
noncomputable def input (L : Loop) (z w v e : ℕ → ℝ) : Array ℝ :=
  vec L.n z ++ vec L.n w ++ vec L.m v ++ vec L.n e

section entries

variable (L : Loop) (z w v e : ℕ → ℝ)

lemma input_z {j : ℕ} (h : j < L.n) : at0 (input L z w v e) (0 + j) = z j := by
  simp only [input, at0_append, Array.size_append, vec_size, Nat.zero_add]
  rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left h, at0_vec, ite_eq_left h]

lemma input_w {j : ℕ} (h : j < L.n) : at0 (input L z w v e) (L.n + j) = w j := by
  simp only [input, at0_append, Array.size_append, vec_size]
  rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega), at0_vec,
    Nat.add_sub_cancel_left, ite_eq_left h]

lemma input_v {j : ℕ} (h : j < L.m) : at0 (input L z w v e) (L.n + L.n + j) = v j := by
  simp only [input, at0_append, Array.size_append, vec_size]
  rw [ite_eq_left (by omega), ite_eq_right (by omega), at0_vec, Nat.add_sub_cancel_left,
    ite_eq_left h]

lemma input_e {j : ℕ} (h : j < L.n) : at0 (input L z w v e) (L.n + L.n + L.m + j) = e j := by
  simp only [input, at0_append, Array.size_append, vec_size]
  rw [ite_eq_right (by omega), at0_vec, Nat.add_sub_cancel_left, ite_eq_left h]

end entries

/-- The output of an affine map given by lists of its rows. -/
lemma at0_affine {n : ℕ} (rows : ℕ → List (ℕ × ℚ)) (b : Array ℚ) (hb : b.size = n) (x : Array ℝ)
    {i : ℕ} (hi : i < n) :
    at0 (Array.zipWith (fun row (bi : ℚ) => (bi : ℝ) + sdotR row x)
      ((Array.range n).map fun i => (rows i).toArray) b) i =
      (at0 b i : ℚ) + ((rows i).map fun p => (p.2 : ℝ) * at0 x p.1).sum := by
  rw [at0_zipWith, dite_eq_left_of_eq_true (eq_true ⟨by simpa using hi, by omega⟩), sdotR_eq,
    at0_eq b, dite_eq_left_of_eq_true (eq_true (by omega))]
  simp

/-- The state in its own coordinates. -/
noncomputable def ofZ (L : Frame) (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range L.n, (ent L.T i j : ℝ) * z j

/-- **The graph computes a step of the loop**: entry `i` of its output is entry `i` of `T⁻¹ x⁺`. -/
theorem gEval_ops (L : Loop) (z w v e : ℕ → ℝ) {i : ℕ} (hi : i < L.n) :
    at0 (gEval (ops L).toList (input L z w v e)) i =
      ∑ k ∈ range L.n, (ent L.Ti i k : ℝ) *
        (∑ j ∈ range L.n, (ent L.A k j : ℝ) * ofZ L z j +
          ∑ j ∈ range L.m, (ent L.B k j : ℝ) *
            (at0 (gEval L.net.toList (vec L.n fun i => ofZ L z i + e i)) j + v j) +
          w k + (at0 L.c k : ℚ)) := by
  set inp := input L z w v e with hinp
  set y := vec L.n fun i => ofZ L z i + e i with hy
  set u := gEval L.net.toList y with hu
  -- the measured state
  have hy1 : (measured L).evalR #[inp] = y := by
    have hs : ((measured L).evalR #[inp]).size = L.n := by simp [measured, GOp.evalR]
    refine Array.ext (by rw [hs, hy, vec_size]) fun j h1 h2 => ?_
    have hj : j < L.n := hs ▸ h1
    have e1 := at0_eq ((measured L).evalR #[inp]) j
    have e2 := at0_eq y j
    rw [dite_eq_left_of_eq_true (eq_true h1)] at e1
    rw [dite_eq_left_of_eq_true (eq_true h2)] at e2
    rw [← e1, ← e2, hy, at0_vec, ite_eq_left hj]
    have hn0 : node #[inp] 0 = inp := by simp [node]
    simp only [measured, GOp.evalR, hn0]
    rw [at0_affine _ _ (by simp) _ hj, List.map_append, List.sum_append, sum_rowOf]
    have h0 : at0 (Array.replicate L.n (0 : ℚ)) j = 0 := by rw [at0_eq]; split_ifs <;> simp
    rw [h0, ofZ]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.cast_zero,
      Rat.cast_one, one_mul, add_zero, zero_add]
    rw [input_e L z w v e hj]
    congr 1
    exact sum_congr rfl fun t ht => by
      have := input_z L z w v e (mem_range.1 ht)
      rw [Nat.zero_add] at this; rw [this]
  -- the controller
  set r' := (L.net.toList.map shift).foldl (fun vs op => vs.push (op.evalR vs)) #[inp, y] with hr'
  obtain ⟨s1, s2, s3⟩ := run_shift L.net.toList #[y] #[inp, y] rfl fun i => by
    rcases i with _ | i <;> simp [node]
  rw [← hr'] at s1 s2 s3
  have hsize : r'.size = L.net.size + 2 := by
    rw [s1, (foldl_node L.net.toList #[y]).1]; simp; omega
  have hur : node r' (L.net.size + 1) = u := by
    rw [s2, hu, gEval, gRun]; simp
  have hir : node r' 0 = inp := by rw [s3]; simp [node]
  -- the plant and the command
  have hfold : gEval (ops L).toList inp = node (((r'.push ((plant L).evalR r')).push
      ((command L (L.net.size + 1)).evalR (r'.push ((plant L).evalR r')))).push
      ((GOp.add (L.net.size + 2) (L.net.size + 3)).evalR ((r'.push ((plant L).evalR r')).push
        ((command L (L.net.size + 1)).evalR (r'.push ((plant L).evalR r'))))))
      (L.net.size + 4) := by
    unfold gEval gRun ops
    simp only [Array.toList_append, List.foldl_append, Array.toList_map, List.foldl_cons,
      List.foldl_nil, List.length_append, List.length_map, Array.length_toList,
      List.length_cons, List.length_nil]
    have : (#[inp] : Array (Array ℝ)).push ((measured L).evalR #[inp]) = #[inp, y] := by
      rw [hy1]; rfl
    rw [this, ← hr']
    congr 1; omega
  set p := (plant L).evalR r' with hp
  set q := (command L (L.net.size + 1)).evalR (r'.push p) with hq
  have hadd : gEval (ops L).toList inp = Array.zipWith (· + ·) p q := by
    rw [hfold, node_push, ite_eq_left (by simp [hsize])]
    simp only [GOp.evalR]
    have n1 : node ((r'.push p).push q) (L.net.size + 2) = p := by
      rw [node_push, ite_eq_right (by simp [hsize]), node_push, ite_eq_left hsize.symm]
    have n2 : node ((r'.push p).push q) (L.net.size + 3) = q := by
      rw [node_push, ite_eq_left (by simp [hsize])]
    rw [n1, n2]
  have hps : p.size = L.n := by simp [hp, plant, GOp.evalR]
  have hqs : q.size = L.n := by simp [hq, command, GOp.evalR]
  have hpi : at0 p i = ∑ k ∈ range L.n, (ent L.Ti i k : ℝ) *
      (∑ j ∈ range L.n, (ent L.A k j : ℝ) * ofZ L z j +
        ∑ j ∈ range L.m, (ent L.B k j : ℝ) * v j + w k + (at0 L.c k : ℚ)) := by
    rw [hp]
    simp only [plant, GOp.evalR, hir]
    rw [at0_affine _ _ (by simp) _ hi, at0_rangeMap, ite_eq_left hi, rsum_cast]
    simp only [List.map_append, List.sum_append, sum_rowOf]
    have i1 : ∀ f : ℕ → ℝ, ∑ j ∈ range L.n, f j * at0 inp (0 + j) = ∑ j ∈ range L.n, f j * z j :=
      fun f => sum_congr rfl fun t ht => by rw [hinp, input_z L z w v e (mem_range.1 ht)]
    have i2 : ∀ f : ℕ → ℝ, ∑ j ∈ range L.n, f j * at0 inp (L.n + j) = ∑ j ∈ range L.n, f j * w j :=
      fun f => sum_congr rfl fun t ht => by rw [hinp, input_w L z w v e (mem_range.1 ht)]
    have i3 : ∀ f : ℕ → ℝ, ∑ j ∈ range L.m, f j * at0 inp (L.n + L.n + j) =
        ∑ j ∈ range L.m, f j * v j :=
      fun f => sum_congr rfl fun t ht => by rw [hinp, input_v L z w v e (mem_range.1 ht)]
    rw [i1, i2, i3]
    simp only [mulE_cast, ofZ, mul_add, sum_add_distrib, mul_sum, sum_mul]
    push_cast
    have c1 : ∑ x ∈ range L.n, ∑ k ∈ range L.n, ∑ l ∈ range L.n,
        ((ent L.Ti i k : ℚ) : ℝ) * (((ent L.A k l : ℚ) : ℝ) * ((ent L.T l x : ℚ) : ℝ)) * z x =
        ∑ k ∈ range L.n, ∑ l ∈ range L.n, ∑ x ∈ range L.n,
          ((ent L.Ti i k : ℚ) : ℝ) *
            (((ent L.A k l : ℚ) : ℝ) * (((ent L.T l x : ℚ) : ℝ) * z x)) := by
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun l _ => sum_congr rfl fun x _ => by ring
    have c2 : ∑ x ∈ range L.m, ∑ k ∈ range L.n,
        ((ent L.Ti i k : ℚ) : ℝ) * ((ent L.B k x : ℚ) : ℝ) * v x =
        ∑ k ∈ range L.n, ∑ x ∈ range L.m,
          ((ent L.Ti i k : ℚ) : ℝ) * (((ent L.B k x : ℚ) : ℝ) * v x) := by
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun x _ => by ring
    rw [c1, c2]; ring
  have hqi : at0 q i = ∑ k ∈ range L.n, (ent L.Ti i k : ℝ) *
      ∑ j ∈ range L.m, (ent L.B k j : ℝ) * at0 u j := by
    have hn : node (r'.push p) (L.net.size + 1) = u := by
      rw [node_push, ite_eq_right (by omega), hur]
    rw [hq]
    simp only [command, GOp.evalR, hn]
    rw [at0_affine _ _ (by simp) _ hi, sum_rowOf]
    have h0 : at0 (Array.replicate L.n (0 : ℚ)) i = 0 := by rw [at0_eq]; split_ifs <;> simp
    rw [h0]
    simp only [mulE_cast, sum_mul, mul_sum, Rat.cast_zero, zero_add]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun x _ => by ring
  rw [hadd, at0_zipWith', ite_eq_left ⟨by omega, by omega⟩, hpi, hqi, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [mul_add, sum_add_distrib]
  ring

/-! ### A step -/

lemma inverse_eq {L : Frame} (h : inverseOk L = true) {i j : ℕ} (hi : i < L.n) (hj : j < L.n) :
    ∑ k ∈ range L.n, (ent L.T i k : ℝ) * ent L.Ti k j = if i = j then 1 else 0 := by
  simp only [inverseOk, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have := h i hi j hj
  rw [← mulE_cast, this]
  split_ifs <;> simp

lemma dotR_unit (n i : ℕ) (hi : i < n) (s : ℚ) (y : Array ℝ) :
    dotR ((List.range n).map fun j => if j = i then s else 0) y = s * at0 y i := by
  unfold dotR
  rw [rowL_eq, List.length_map, List.length_range, sum_eq_single i]
  · simp [List.getD_eq_getElem?_getD, hi]
  · intro j hj hji
    simp [List.getD_eq_getElem?_getD, mem_range.1 hj, hji]
  · intro h; exact absurd (mem_range.2 hi) h

/-- What the claims of `within` say. -/
lemma within_spec {n : ℕ} {lo hi : ℕ → ℚ} {y : Array ℝ}
    (h : ∀ cd ∈ within n lo hi, dotR cd.1 y ≤ cd.2) {i : ℕ} (hi' : i < n) :
    (lo i : ℝ) ≤ at0 y i ∧ at0 y i ≤ hi i := by
  have hmem : ∀ cd ∈ [(((List.range n).map fun j => if j = i then (1 : ℚ) else 0), hi i),
      (((List.range n).map fun j => if j = i then (-1 : ℚ) else 0), -lo i)],
      cd ∈ within n lo hi := fun cd hcd =>
    List.mem_flatMap.2 ⟨i, List.mem_range.2 hi', hcd⟩
  have h1 := h _ (hmem _ (List.mem_cons_self ..))
  have h2 := h _ (hmem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  simp only [dotR_unit _ _ hi'] at h1 h2
  push_cast at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- The state from its coordinates, from the coordinates of the state. -/
lemma ofZ_inverse {L : Frame} (hT : inverseOk L = true) (x : ℕ → ℝ) {i : ℕ} (hi : i < L.n) :
    ofZ L (fun j => ∑ k ∈ range L.n, (ent L.Ti j k : ℝ) * x k) i = x i := by
  simp only [ofZ, mul_sum]
  rw [sum_comm]
  have : ∀ k ∈ range L.n, ∑ j ∈ range L.n, (ent L.T i j : ℝ) * ((ent L.Ti j k : ℝ) * x k) =
      if i = k then x k else 0 := fun k hk => by
    simp only [← mul_assoc]
    rw [← sum_mul, inverse_eq hT hi (mem_range.1 hk)]
    split_ifs <;> simp
  rw [sum_congr rfl this, sum_ite_eq (range L.n) i, ite_eq_left (mem_range.2 hi)]

/-- **A passing proof takes the states of a region into the next one**, whatever the disturbance and
the errors within their bounds. -/
theorem step_mem {L : Loop} (hT : inverseOk L = true) {S S' : Region} {t : GraphProof.Tree}
    (h : GraphFast.check (query L S S') t = true) {x x' : Array ℝ} (hx : In L S x)
    (hn : Next L x x') : In L S' x' := by
  obtain ⟨hxs, z, hz, hxz⟩ := hx
  obtain ⟨hxs', w, v, e, hw, hv, he, hstep⟩ := hn
  have hbox : BoxA (query L S S').lo (query L S S').hi (input L z w v e) := by
    refine boxA_append (boxA_append (boxA_append (boxA_vec hz) ?_) ?_) ?_
    · exact boxA_vec fun j hj => by have := abs_le.1 (hw j hj); push_cast; exact this
    · exact boxA_vec fun j hj => by have := abs_le.1 (hv j hj); push_cast; exact this
    · exact boxA_vec fun j hj => by have := abs_le.1 (he j hj); push_cast; exact this
  have hc := GraphFast.sound_all h rfl hbox
  -- the next state, in the coordinates of the regions
  have hmeas : (vec L.n fun i => at0 x i + e i) = vec L.n fun i => ofZ L z i + e i := by
    unfold vec
    refine Array.map_congr_left fun i hi => ?_
    rw [hxz i (by simpa using hi)]; rfl
  have hout : ∀ i < L.n, at0 (gEval (ops L).toList (input L z w v e)) i =
      ∑ k ∈ range L.n, (ent L.Ti i k : ℝ) * at0 x' k := fun i hi => by
    rw [gEval_ops L z w v e hi]
    refine sum_congr rfl fun k hk => ?_
    rw [hstep k (mem_range.1 hk), hmeas]
    congr 4
    exact sum_congr rfl fun j hj => by rw [hxz j (mem_range.1 hj)]; rfl
  refine ⟨hxs', fun i => ∑ k ∈ range L.n, (ent L.Ti i k : ℝ) * at0 x' k, fun i hi => ?_,
    fun i hi => ?_⟩
  · have := within_spec hc hi
    have e1 : (query L S S').ops = ops L := rfl
    rwa [e1, hout i hi] at this
  · exact (ofZ_inverse hT _ hi).symm

/-- A limit that holds in a region holds for its states. -/
theorem limit_mem {L : Frame} {S : Region} {l : Array ℚ × ℚ} (h : limitOk L S l = true)
    {x : Array ℝ} (hx : In L S x) : ∑ i ∈ range L.n, ((at0 l.1 i : ℚ) : ℝ) * at0 x i ≤ l.2 := by
  obtain ⟨-, z, hz, hxz⟩ := hx
  simp only [limitOk, decide_eq_true_eq] at h
  have h' : ((rsum L.n (fun j =>
      if 0 ≤ rsum L.n (fun i => at0 l.1 i * ent L.T i j) then
        rsum L.n (fun i => at0 l.1 i * ent L.T i j) * at0 S.2 j
      else rsum L.n (fun i => at0 l.1 i * ent L.T i j) * at0 S.1 j) : ℚ) : ℝ) ≤ l.2 := by
    exact_mod_cast h
  refine le_trans ?_ h'
  rw [rsum_cast, sum_congr rfl fun i hi => by rw [hxz i (mem_range.1 hi), mul_sum], sum_comm]
  refine sum_le_sum fun j hj => ?_
  have hg : ∑ i ∈ range L.n, ((at0 l.1 i : ℚ) : ℝ) * ((ent L.T i j : ℝ) * z j) =
      ((rsum L.n (fun i => at0 l.1 i * ent L.T i j) : ℚ) : ℝ) * z j := by
    rw [rsum_cast, sum_mul]
    exact sum_congr rfl fun i _ => by push_cast; ring
  rw [hg]
  obtain ⟨z1, z2⟩ := hz j (mem_range.1 hj)
  split_ifs with hs
  · push_cast; exact mul_le_mul_of_nonneg_left z2 (by exact_mod_cast hs)
  · push_cast; exact mul_le_mul_of_nonpos_left z1 (by exact_mod_cast (not_le.1 hs).le)

/-! ### Every time -/

/-- The region at time `t`: the regions in turn, then the last one. -/
def region {α : Type} [Inhabited α] (Ss : List α) (t : ℕ) : α :=
  Ss.getD (min t (Ss.length - 1)) default

lemma steps_region {α : Type} [Inhabited α] : ∀ (Ss : List α), Ss ≠ [] → ∀ t,
    (region Ss t, region Ss (t + 1)) ∈ steps Ss
  | [], h, _ => absurd rfl h
  | [S], _, t => by simp [region, steps]
  | S :: S' :: Ss, _, t => by
    rcases t with _ | t
    · simp [region, steps]
    · have := steps_region (S' :: Ss) (by simp) t
      have e : ∀ t, region (S :: S' :: Ss) (t + 1) = region (S' :: Ss) t := fun t => by
        unfold region
        rw [show min (t + 1) ((S :: S' :: Ss).length - 1) =
          min t ((S' :: Ss).length - 1) + 1 by simp, List.getD_cons_succ]
      rw [e, e]
      exact List.mem_cons_of_mem _ this

/-- A chain whose steps all pass a test passes it at each time. -/
lemma chain {α : Type} [Inhabited α] {Ss : List α} {ts : List GraphProof.Tree}
    {ok : α × α → GraphProof.Tree → Bool} (hne : Ss ≠ []) (hlen : (steps Ss).length = ts.length)
    (h : ((steps Ss).zip ts).all (fun p => ok p.1 p.2) = true) (t : ℕ) :
    ∃ tr, ok (region Ss t, region Ss (t + 1)) tr = true := by
  obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem (steps_region Ss hne t)
  have hk' : k < ((steps Ss).zip ts).length := by rw [List.length_zip, ← hlen]; simpa using hk
  have := List.all_eq_true.1 h _ (List.getElem_mem hk')
  rw [List.getElem_zip, hkeq] at this
  exact ⟨_, this⟩

/-- The region of a time is one of the chain. -/
lemma region_mem {α : Type} [Inhabited α] {Ss : List α} (hne : Ss ≠ []) (t : ℕ) :
    region Ss t ∈ Ss := by
  have hpos := List.length_pos_iff.2 hne
  unfold region
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  exact List.getElem_mem _

variable {L : Loop} {Ss : List Region} {ls : List (Array ℚ × ℚ)} {ts : List GraphProof.Tree}

/-- **From the first region, the state is in the region of each time, for ever**: `x t` is any
motion of the loop, whatever the disturbance and the errors at each step, within their bounds. -/
theorem stays (h : check L Ss ls ts = true) {x : ℕ → Array ℝ} (h0 : In L (region Ss 0) (x 0))
    (hx : ∀ t, Next L (x t) (x (t + 1))) (t : ℕ) : In L (region Ss t) (x t) := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hT, hne⟩, hlen⟩, hall⟩, -⟩ := h
  induction t with
  | zero => exact h0
  | succ t ih =>
    obtain ⟨tr, this⟩ :=
      chain (ok := fun p t => GraphFast.check (query L p.1 p.2) t) hne hlen hall t
    exact step_mem hT this ih (hx t)

/-- **Every limit holds at every time.** -/
theorem limits (h : check L Ss ls ts = true) {x : ℕ → Array ℝ} (h0 : In L (region Ss 0) (x 0))
    (hx : ∀ t, Next L (x t) (x (t + 1))) (t : ℕ) :
    ∀ l ∈ ls, ∑ i ∈ range L.n, ((at0 l.1 i : ℚ) : ℝ) * at0 (x t) i ≤ l.2 := by
  intro l hl
  have hin := stays h h0 hx t
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, beq_iff_eq,
    List.all_eq_true] at h
  obtain ⟨⟨-, hne⟩, -⟩ := h.1.1
  exact limit_mem (h.2 _ (region_mem hne t) l hl) hin

end NeuralLoop

end Control

end Englib
