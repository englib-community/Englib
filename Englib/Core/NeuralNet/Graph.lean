/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Graph.Defs
public import Englib.Core.NeuralNet

/-!
# Networks as graphs of operations: bounds on the outputs over a box of inputs

`Englib.Core.NeuralNet` bounds a chain of dense layers with ReLU between them. Networks in use
have more: convolutions (sparse affine maps), batch normalisations (affine maps, folded into the
layer before them at inference), residual connections (sums), max pooling and leaky ReLUs. This
module takes a network as a list of operations, each reading the vectors of earlier nodes
(`GOp`): sparse affine maps, ReLU, leaky ReLU (slope `a ≥ 0`), sums and maxima over groups.

**The bound.** Each operation maps boxes to boxes (interval bound propagation): an affine map by
the sign of each weight (`sdotLo`, `sdotHi`), the others because they are monotone in each
input. The boxes of all the nodes are computed in order (`gBoxes`), and every node's vector lies
in its box (`gRun_mem`).

A property of the outputs (a robustness margin `y_k − y_j`, a weighted sum) is one more affine
node: its bounds are the property's.

## Main definitions

* `NeuralNet.BoxA`: a vector of an array box.

## Main statements

* `NeuralNet.gEval_mem_gBounds`: **every input in the box gives an output in the propagated
  box**, if every operation met its conditions.
* `NeuralNet.gEval_mem_of_cells`: the same on a split of the box.

## Implementation notes

Vectors are arrays, entries read with a default of 0 (`at0`), so that sparse rows read their
inputs in constant time; a box of arrays is stated entry by entry (`BoxA`). An index outside a
vector reads 0 in the vector and in its box alike, and a node that does not exist is empty, so
the theorems need no condition on the indices; the checker refuses malformed graphs for clarity.

## Tags

neural network, convolution, residual network, max pooling, leaky ReLU, interval bound
propagation

## Summary

- Contents: networks as graphs of sparse affine maps, ReLU, leaky ReLU, sums and max pooling
- Results: **every input in a box gives an output within the computed bounds**
-/

@[expose] public section

namespace Englib

namespace NeuralNet

/-- `x` lies in the box `[l, u]` of arrays: the same sizes, and every entry between. -/
def BoxA (l u x : Array ℚ) : Prop :=
  l.size = x.size ∧ u.size = x.size ∧ ∀ j, at0 l j ≤ at0 x j ∧ at0 x j ≤ at0 u j

lemma at0_eq (x : Array ℚ) (j : ℕ) : at0 x j = if h : j < x.size then x[j] else 0 := by
  unfold at0
  rw [Array.getD_eq_getD_getElem?]
  split_ifs with h
  · simp [h]
  · simp [Array.getElem?_eq_none (by omega : x.size ≤ j)]

lemma at0_map (f : ℚ → ℚ) (x : Array ℚ) (j : ℕ) :
    at0 (x.map f) j = if j < x.size then f (at0 x j) else 0 := by
  rw [at0_eq, at0_eq]
  by_cases h : j < x.size <;> simp [h]

lemma at0_zipWith {α β : Type} (f : α → β → ℚ) (a : Array α) (b : Array β) (j : ℕ) :
    at0 (Array.zipWith f a b) j = if h : j < a.size ∧ j < b.size then f a[j] b[j] else 0 := by
  rw [at0_eq]
  split_ifs with h1 h2 h2
  · simp
  · simp [Array.size_zipWith] at h1; omega
  · simp [Array.size_zipWith] at h1; omega
  · rfl

/-- A monotone map, entry by entry, keeps a vector in the mapped box. -/
lemma box_map {f : ℚ → ℚ} (hf : ∀ a b, a ≤ b → f a ≤ f b) {l u x : Array ℚ}
    (h : BoxA l u x) : BoxA (l.map f) (u.map f) (x.map f) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [h1], by simp [h2], fun j => ?_⟩
  rw [at0_map, at0_map, at0_map, h1, h2]
  split_ifs
  · exact ⟨hf _ _ (h3 j).1, hf _ _ (h3 j).2⟩
  · exact ⟨le_rfl, le_rfl⟩

/-- A sum of two vectors lies in the sum of their boxes. -/
lemma box_add {la ua xa lb ub xb : Array ℚ} (ha : BoxA la ua xa) (hb : BoxA lb ub xb) :
    BoxA (Array.zipWith (· + ·) la lb) (Array.zipWith (· + ·) ua ub)
      (Array.zipWith (· + ·) xa xb) := by
  obtain ⟨a1, a2, a3⟩ := ha
  obtain ⟨b1, b2, b3⟩ := hb
  refine ⟨by simp [a1, b1], by simp [a2, b2], fun j => ?_⟩
  rw [at0_zipWith, at0_zipWith, at0_zipWith]
  simp only [a1, a2, b1, b2]
  split_ifs with h
  · have e1 := (a3 j); have e2 := (b3 j)
    have p1 : j < la.size := by omega
    have p2 : j < xa.size := by omega
    have p3 : j < ua.size := by omega
    have p4 : j < lb.size := by omega
    have p5 : j < xb.size := by omega
    have p6 : j < ub.size := by omega
    simp only [at0_eq, p1, p2, p3, p4, p5, p6, dite_true] at e1 e2
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  · exact ⟨le_rfl, le_rfl⟩

/-- A sparse row times a vector of the box lies between `sdotLo` and `sdotHi`. -/
lemma sdot_mem {l u x : Array ℚ} (h : ∀ j, at0 l j ≤ at0 x j ∧ at0 x j ≤ at0 u j)
    (row : Array (ℕ × ℚ)) : sdotLo row l u ≤ sdot row x ∧ sdot row x ≤ sdotHi row l u := by
  unfold sdotLo sdot sdotHi
  rw [← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList]
  suffices key : ∀ (ps : List (ℕ × ℚ)) (a s c : ℚ), a ≤ s → s ≤ c →
      ps.foldl (fun s p => s + (if 0 ≤ p.2 then p.2 * at0 l p.1 else p.2 * at0 u p.1)) a ≤
        ps.foldl (fun s p => s + p.2 * at0 x p.1) s ∧
      ps.foldl (fun s p => s + p.2 * at0 x p.1) s ≤
        ps.foldl (fun s p => s + (if 0 ≤ p.2 then p.2 * at0 u p.1 else p.2 * at0 l p.1)) c from
    key _ 0 0 0 le_rfl le_rfl
  intro ps
  induction ps with
  | nil => intro a s c h1 h2; exact ⟨h1, h2⟩
  | cons p ps ih =>
    intro a s c h1 h2
    simp only [List.foldl_cons]
    obtain ⟨hl, hu⟩ := h p.1
    apply ih
    · split_ifs with hw
      · nlinarith
      · nlinarith
    · split_ifs with hw
      · nlinarith
      · nlinarith

/-- An affine map with sparse rows keeps a vector of the box in the propagated box. -/
lemma box_affine (rows : Array (Array (ℕ × ℚ))) (b : Array ℚ) {l u x : Array ℚ}
    (h : BoxA l u x) :
    BoxA (Array.zipWith (fun row bi => bi + sdotLo row l u) rows b)
      (Array.zipWith (fun row bi => bi + sdotHi row l u) rows b)
      (Array.zipWith (fun row bi => bi + sdot row x) rows b) := by
  refine ⟨by simp, by simp, fun j => ?_⟩
  rw [at0_zipWith, at0_zipWith, at0_zipWith]
  split_ifs with hj
  · obtain ⟨c1, c2⟩ := sdot_mem h.2.2 rows[j]
    constructor <;> linarith
  · exact ⟨le_rfl, le_rfl⟩

/-- The maximum over a group is monotone in the vector. -/
lemma gmax_mono {x y : Array ℚ} (h : ∀ j, at0 x j ≤ at0 y j) (g : Array ℕ) :
    gmax x g ≤ gmax y g := by
  unfold gmax
  rcases g.toList with _ | ⟨j, js⟩
  · exact le_rfl
  · suffices key : ∀ (ks : List ℕ) (a b : ℚ), a ≤ b →
        ks.foldl (fun m k => max m (at0 x k)) a ≤ ks.foldl (fun m k => max m (at0 y k)) b from
      key js _ _ (h j)
    intro ks
    induction ks with
    | nil => intro a b hab; exact hab
    | cons k ks ih => intro a b hab; exact ih _ _ (max_le_max hab (h k))

/-- Max pooling keeps a vector of the box in the propagated box. -/
lemma box_maxpool (groups : Array (Array ℕ)) {l u x : Array ℚ} (h : BoxA l u x) :
    BoxA (groups.map (gmax l)) (groups.map (gmax u)) (groups.map (gmax x)) := by
  refine ⟨by simp, by simp, fun j => ?_⟩
  rw [at0_eq, at0_eq, at0_eq]
  by_cases hj : j < groups.size
  · simp only [Array.size_map, hj, dite_true, Array.getElem_map]
    exact ⟨gmax_mono (fun k => (h.2.2 k).1) _, gmax_mono (fun k => (h.2.2 k).2) _⟩
  · simp [hj]

/-- The leaky ReLU of a slope at least 0 is monotone. -/
lemma leakyR_mono {a : ℚ} (ha : 0 ≤ a) (s t : ℚ) (h : s ≤ t) : leakyR a s ≤ leakyR a t := by
  unfold leakyR
  split_ifs with h1 h2 h2
  · exact h
  · linarith
  · nlinarith
  · exact mul_le_mul_of_nonneg_left h ha

/-- **One operation**: if every node before it lies in its box, its output lies in the
propagated box. -/
theorem GOp.box_mem (op : GOp) {vals : Array (Array ℚ)} {bs : Array (Array ℚ × Array ℚ)}
    (h : ∀ i, BoxA (nodeB bs i).1 (nodeB bs i).2 (node vals i)) (hok : op.ok bs = true) :
    BoxA (op.box bs).1 (op.box bs).2 (op.eval vals) := by
  cases op with
  | affine s rows b => exact box_affine rows b (h s)
  | relu s => exact box_map (fun _ _ hab => max_le_max le_rfl hab) (h s)
  | leaky s a =>
    simp only [GOp.ok, decide_eq_true_eq] at hok
    exact box_map (leakyR_mono hok) (h s)
  | add a b => exact box_add (h a) (h b)
  | maxpool s groups => exact box_maxpool groups (h s)

/-- The empty vector lies in the empty box. -/
lemma boxA_empty : BoxA #[] #[] #[] := ⟨rfl, rfl, fun _ => by simp [at0]⟩

/-- One step of the runs: pushing an operation's output and its box keeps every node in its
box. -/
lemma push_mem (op : GOp) {vals : Array (Array ℚ)} {bs : Array (Array ℚ × Array ℚ)}
    (hs : vals.size = bs.size) (h : ∀ i, BoxA (nodeB bs i).1 (nodeB bs i).2 (node vals i))
    (hok : op.ok bs = true) (i : ℕ) :
    BoxA (nodeB (bs.push (op.box bs)) i).1 (nodeB (bs.push (op.box bs)) i).2
      (node (vals.push (op.eval vals)) i) := by
  unfold nodeB node
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_push,
    Array.getElem?_push]
  by_cases hi : i = bs.size
  · subst hi
    simp only [↓reduceIte, hs, Option.getD_some]
    exact op.box_mem h hok
  · have hi' : ¬ i = vals.size := by omega
    simp only [hi, hi', ↓reduceIte]
    have := h i
    unfold nodeB node at this
    rwa [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?] at this

/-- **Every node lies in its box**: along the run of the operations, if every one met its
conditions. -/
theorem gRun_mem : ∀ (ops : List GOp) (vals : Array (Array ℚ))
    (r : Bool × Array (Array ℚ × Array ℚ)), vals.size = r.2.size →
    (∀ i, BoxA (nodeB r.2 i).1 (nodeB r.2 i).2 (node vals i)) →
    (ops.foldl (fun (r : Bool × Array (Array ℚ × Array ℚ)) op =>
      (r.1 && op.ok r.2, r.2.push (op.box r.2))) r).1 = true →
    ∀ i, BoxA (nodeB (ops.foldl (fun (r : Bool × Array (Array ℚ × Array ℚ)) op =>
        (r.1 && op.ok r.2, r.2.push (op.box r.2))) r).2 i).1
      (nodeB (ops.foldl (fun (r : Bool × Array (Array ℚ × Array ℚ)) op =>
        (r.1 && op.ok r.2, r.2.push (op.box r.2))) r).2 i).2
      (node (ops.foldl (fun vals op => vals.push (op.eval vals)) vals) i)
  | [], _, _, _, h, _ => h
  | op :: ops, vals, r, hs, h, hok => by
    simp only [List.foldl_cons] at hok ⊢
    -- the flag only goes from true to false
    have mono : ∀ (ops : List GOp) (r : Bool × Array (Array ℚ × Array ℚ)),
        (ops.foldl (fun (r : Bool × Array (Array ℚ × Array ℚ)) op =>
          (r.1 && op.ok r.2, r.2.push (op.box r.2))) r).1 = true → r.1 = true := by
      intro ops
      induction ops with
      | nil => intro r h; exact h
      | cons o os ih =>
        intro r h
        have := ih _ h
        simp only [Bool.and_eq_true] at this
        exact this.1
    have h1 := mono ops _ hok
    simp only [Bool.and_eq_true] at h1
    exact gRun_mem ops _ _ (by simp [hs]) (push_mem op hs h h1.2) hok

/-- **Every input in the box gives an output in the propagated box**, if every operation met
its conditions. -/
theorem gEval_mem_gBounds (ops : List GOp) {l u x : Array ℚ} (hx : BoxA l u x)
    (hok : (gBounds ops l u).1 = true) :
    BoxA (gBounds ops l u).2.1 (gBounds ops l u).2.2 (gEval ops x) := by
  have h0 : ∀ i, BoxA (nodeB #[(l, u)] i).1 (nodeB #[(l, u)] i).2 (node #[x] i) := by
    intro i
    rcases i with _ | i
    · exact hx
    · simpa [nodeB, node] using boxA_empty
  exact gRun_mem ops #[x] (true, #[(l, u)]) rfl h0 hok ops.length

/-- A box of lists gives the box of arrays. -/
lemma boxA_of_inBox : ∀ {l u x : List ℚ}, InBox l u x → BoxA l.toArray u.toArray x.toArray
  | [], [], [], _ => by simpa using boxA_empty
  | a :: l, b :: u, c :: x, ⟨h1, h2, h⟩ => by
    obtain ⟨e1, e2, e3⟩ := boxA_of_inBox h
    refine ⟨by simpa using e1, by simpa using e2, fun j => ?_⟩
    rcases j with _ | j
    · simp [at0, h1, h2]
    · have := e3 j
      simpa [at0, Array.getD_eq_getD_getElem?] using this

/-- A box of arrays gives the box of lists. -/
lemma inBox_of_boxA : ∀ {l u x : List ℚ}, BoxA l.toArray u.toArray x.toArray → InBox l u x
  | [], [], [], _ => trivial
  | a :: l, b :: u, c :: x, ⟨h1, h2, h⟩ => by
    have h0 := h 0
    simp only [at0, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_cons_zero,
      Option.getD_some] at h0
    refine ⟨h0.1, h0.2, inBox_of_boxA ⟨by simpa using h1, by simpa using h2, fun j => ?_⟩⟩
    have := h (j + 1)
    simpa [at0, Array.getD_eq_getD_getElem?] using this
  | [], _ :: _, _, ⟨h1, h2, _⟩ | _ :: _, [], _, ⟨h1, h2, _⟩ => by simp at h1 h2; omega
  | [], [], _ :: _, ⟨h1, h2, _⟩ | _ :: _, _ :: _, [], ⟨h1, h2, _⟩ => by simp at h1 h2

/-- **Bounds by cells**: if every cell passes its checks and its propagated box lies inside
`[A, B]`, every input in the box `[l, u]` gives an output in `[A, B]`. -/
theorem gEval_mem_of_cells (ops : List GOp) {l u A B : List ℚ} {ks : List ℕ}
    (hlen : ks.length = l.length) (hk : ∀ k ∈ ks, 0 < k)
    (h : ∀ c ∈ cells l u ks, (gBounds ops c.1.toArray c.2.toArray).1 = true ∧
      Within (gBounds ops c.1.toArray c.2.toArray).2.1.toList
        (gBounds ops c.1.toArray c.2.toArray).2.2.toList A B)
    {x : List ℚ} (hx : InBox l u x) : InBox A B (gEval ops x.toArray).toList := by
  obtain ⟨c, hc, hcx⟩ := exists_cell hlen hk hx
  have hb := gEval_mem_gBounds ops (boxA_of_inBox hcx) (h c hc).1
  refine InBox.mono (h c hc).2 (inBox_of_boxA ?_)
  simpa using hb

end NeuralNet

end Englib
