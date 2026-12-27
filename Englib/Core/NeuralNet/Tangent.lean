/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Tangent.Defs
public import Englib.Core.NeuralNet.GraphProof
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Graphs inside graphs, and the slope of a graph along a motion

A network graph can hold more than a network: the formula of a machine, given by its operations
(`Englib.Core.NeuralNet.Graph`), may stand after its controller. This module puts a graph inside a
larger one, and writes the slope of a graph as a graph again.

**The slope.** When the input of a graph moves with time, how fast do its outputs move? By the chain
rule, each operation gives the slope of its output from the slopes of what it reads. These rules
use products, sines and other operations that graphs already have. So the slope of a graph is a few
more operations after it, and whatever proves bounds of graphs also proves bounds of slopes: those
that say how far a differential equation goes in one step, for one.

## Main definitions

* `NeuralNet.place`: the operations of a graph inside a larger one.
* `NeuralNet.Tangent.go`: the operations that compute the slopes of a graph.

## Main statements

* `NeuralNet.run_place`: a graph inside a larger one computes what it computes alone.
* `NeuralNet.Tangent.go_spec`: **the operations of `go` compute the derivative of the output**, for
  any differentiable motion of the input.
* `NeuralNet.Tangent.continuous_node`: the nodes of a smooth graph move without jumps.
* `NeuralNet.recip_ne`: no reciprocal of 0 is taken where the boxes of the nodes leave out 0.

## Implementation notes

Only operations with a slope everywhere are allowed: affine maps, sums, products, squares,
exponentials, reciprocals (away from 0), sines and cosines. A ReLU has no slope at 0.

## Tags

automatic differentiation, forward mode, chain rule, computational graph

## Summary

- Contents: a graph of operations inside a larger one, and the slope of a graph as a graph
- Results: **the slope written as operations is the derivative of the graph's output**, for any
  differentiable motion of its input
-/

@[expose] public section

namespace Englib

namespace NeuralNet

open Finset
open GraphProof (node_push foldl_node at0_out step_gRun sdotR_eq)

/-! ### A graph inside a larger one -/

/-- One more node. -/
noncomputable abbrev pushOp (vals : Array (Array ℝ)) (op : GOp) : Array (Array ℝ) :=
  vals.push (op.evalR vals)

lemma evalR_rename {f : ℕ → ℕ} {vals vals' : Array (Array ℝ)}
    (h : ∀ i, node vals' (f i) = node vals i) (op : GOp) :
    (op.rename f).evalR vals' = op.evalR vals := by
  cases op <;> simp only [GOp.rename, GOp.evalR, h]

lemma foldl_place {s base : ℕ} (hs : s < base) : ∀ (ops : List GOp) (vals vals' : Array (Array ℝ)),
    vals'.size + 1 = base + vals.size → 1 ≤ vals.size →
    (∀ i, node vals' (placed s base i) = node vals i) →
      ∀ i, node ((place s base ops).foldl pushOp vals') (placed s base i) =
        node (ops.foldl pushOp vals) i
  | [], _, _, _, _, h => h
  | op :: ops, vals, vals', h1, h2, h => by
    simp only [place, List.map_cons, List.foldl_cons, pushOp, evalR_rename h]
    refine foldl_place hs ops _ _ (by simp only [Array.size_push]; omega) (by simp) fun i => ?_
    rw [node_push, node_push, h]
    have : placed s base i = vals'.size ↔ i = vals.size := by
      unfold placed
      split_ifs <;> omega
    simp only [this]

/-- **A graph inside a larger one computes what it computes alone**: when node `s` holds its input
`x`, and its operations come after the `vals'.size` nodes there are. -/
theorem run_place {s : ℕ} (ops : List GOp) {vals' : Array (Array ℝ)} {x : Array ℝ}
    (hs : s < vals'.size) (hx : node vals' s = x) (i : ℕ) :
    node ((place s vals'.size ops).foldl pushOp vals') (placed s vals'.size i) =
      node (gRun ops x) i := by
  refine foldl_place hs ops #[x] vals' (by simp) (by simp) (fun j => ?_) i
  rcases j with _ | j
  · simpa [placed, node] using hx
  · simp [placed, node]

/-- No reciprocal of 0 is taken where the boxes of the nodes leave out 0. -/
theorem recip_ne_aux : ∀ (ops : List GOp) (vals : Array (Array ℝ))
    (r : Bool × Array (Array ℚ × Array ℚ)), vals.size = r.2.size →
    (∀ i, BoxA (nodeB r.2 i).1 (nodeB r.2 i).2 (node vals i)) →
    (ops.foldl (fun (r : Bool × Array (Array ℚ × Array ℚ)) op =>
      (r.1 && op.ok r.2, r.2.push (op.box r.2))) r).1 = true →
    ∀ i s, ops[i]? = some (.recip s) → s < vals.size + i →
      ∀ k < (node (ops.foldl pushOp vals) s).size, at0 (node (ops.foldl pushOp vals) s) k ≠ 0
  | [], _, _, _, _, _, i, s, h, _ => by simp at h
  | op :: ops, vals, r, hs, h, hok, i, s, hi, hsi => by
    simp only [List.foldl_cons] at hok ⊢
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
    rcases i with _ | i
    · obtain rfl : op = .recip s := by simpa using hi
      have e : node (ops.foldl pushOp (pushOp vals (.recip s))) s = node vals s := by
        rw [(foldl_node ops _).2 s (by simp; omega), node_push, ite_eq_right (by omega)]
      rw [e]
      intro k hk
      obtain ⟨b1, b2, b3⟩ := h s
      have h0 := noZero_of_ok h1.2 k (by rw [b1]; exact hk) (by rw [b2]; exact hk)
      simp only [noZero, Bool.or_eq_true, decide_eq_true_eq] at h0
      rcases h0 with h0 | h0
      · have : (0 : ℝ) < at0 (nodeB r.2 s).1 k := by exact_mod_cast h0
        exact (this.trans_le (b3 k).1).ne'
      · have : ((at0 (nodeB r.2 s).2 k : ℚ) : ℝ) < 0 := by exact_mod_cast h0
        exact ((b3 k).2.trans_lt this).ne
    · exact recip_ne_aux ops _ _ (by simp [hs]) (push_mem op hs h h1.2) hok i s (by simpa using hi)
        (by simp; omega)

/-- **No reciprocal of 0 is taken where the boxes of the nodes leave out 0.** -/
theorem recip_ne {ops : List GOp} {l u : Array ℚ} {x : Array ℝ} (hx : BoxA l u x)
    (hok : (gBoxes ops l u).1 = true) {i s : ℕ} (hi : ops[i]? = some (.recip s)) (hs : s ≤ i) :
    ∀ k < (node (gRun ops x) s).size, at0 (node (gRun ops x) s) k ≠ 0 := by
  refine recip_ne_aux ops #[x] (true, #[(l, u)]) rfl (fun i => ?_) hok i s hi (by simp; omega)
  rcases i with _ | i
  · exact hx
  · simpa [nodeB, node] using boxA_empty

namespace Tangent

/-! ### The rules -/

variable {S : Set ℝ} {t : ℝ}

/-- `D` holds the slopes at time `t` of the entries of a vector that moves. -/
def Slope (S : Set ℝ) (t : ℝ) (A : ℝ → Array ℝ) (D : Array ℝ) : Prop :=
  D.size = (A t).size ∧ ∀ c, HasDerivWithinAt (fun s => at0 (A s) c) (at0 D c) S t

lemma slope_map {A : ℝ → Array ℝ} {D D' : Array ℝ} {n : ℕ} (hn : ∀ s, (A s).size = n)
    (h : Slope S t A D) {g : ℝ → ℝ} {g' : ℕ → ℝ}
    (hg : ∀ c < n, HasDerivAt g (g' c) (at0 (A t) c)) (h1 : D'.size = n)
    (h2 : ∀ c < n, at0 D' c = g' c * at0 D c) : Slope S t (fun s => (A s).map g) D' := by
  refine ⟨by simp [h1, hn], fun c => ?_⟩
  by_cases hc : c < n
  · simp only [at0_map, hn, hc, ↓reduceIte, h2 c hc]
    exact (hg c hc).comp_hasDerivWithinAt t (h.2 c)
  · simp only [at0_map, hn, hc, ↓reduceIte]
    rw [at0_out (by omega)]
    exact hasDerivWithinAt_const ..

lemma slope_zip {A B : ℝ → Array ℝ} {D : Array ℝ} {n m : ℕ} (hn : ∀ s, (A s).size = n)
    (hm : ∀ s, (B s).size = m) (g : ℝ → ℝ → ℝ) (h1 : D.size = min n m)
    (h2 : ∀ c, c < n ∧ c < m →
      HasDerivWithinAt (fun s => g (at0 (A s) c) (at0 (B s) c)) (at0 D c) S t) :
    Slope S t (fun s => Array.zipWith g (A s) (B s)) D := by
  refine ⟨by simp [h1, hn, hm], fun c => ?_⟩
  by_cases hc : c < n ∧ c < m
  · simp only [at0_zipWith', hn, hm, hc, and_self, ↓reduceIte]
    exact h2 c hc
  · simp only [at0_zipWith', hn, hm, hc, ↓reduceIte]
    rw [at0_out (by omega)]
    exact hasDerivWithinAt_const ..

lemma slope_affine {A : ℝ → Array ℝ} {D : Array ℝ} (h : Slope S t A D)
    (rows : Array (Array (ℕ × ℚ))) (b : Array ℚ) :
    Slope S t (fun s => Array.zipWith (fun row (bi : ℚ) => (bi : ℝ) + sdotR row (A s)) rows b)
      (Array.zipWith (fun row (bi : ℚ) => (bi : ℝ) + sdotR row D) rows
        (Array.replicate b.size 0)) := by
  refine ⟨by simp, fun c => ?_⟩
  by_cases hc : c < rows.size ∧ c < b.size
  · simp only [at0_zipWith, Array.size_replicate, hc, and_self, ↓reduceDIte, sdotR_eq,
      Array.getElem_replicate, Rat.cast_zero, zero_add]
    refine HasDerivWithinAt.const_add _ ?_
    induction rows[c].toList with
    | nil => simpa using hasDerivWithinAt_const ..
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      exact ((h.2 p.1).const_mul _).add ih
  · simp only [at0_zipWith, Array.size_replicate, hc, ↓reduceDIte]
    exact hasDerivWithinAt_const ..

lemma evalR_size {i : ℕ} {op : GOp} (h : opOk i op = true) (vals : Array (Array ℝ)) :
    (op.evalR vals).size = sizeOf (fun s => (node vals s).size) op := by
  cases op <;> simp_all [opOk, GOp.evalR, sizeOf]

lemma sizeOf_congr {i : ℕ} {op : GOp} (h : opOk i op = true) {z z' : ℕ → ℕ}
    (hz : ∀ j ≤ i, z j = z' j) : sizeOf z op = sizeOf z' op := by
  cases op <;> simp_all [opOk, reads, sizeOf]

lemma neg_eval (vals : Array (Array ℝ)) (s : ℕ) :
    ((neg s (node vals s).size).evalR vals).size = (node vals s).size ∧
      ∀ c, at0 ((neg s (node vals s).size).evalR vals) c = -at0 (node vals s) c := by
  refine ⟨by simp [neg, GOp.evalR], fun c => ?_⟩
  by_cases hc : c < (node vals s).size
  · simp [neg, GOp.evalR, at0_zipWith, hc, sdotR]
  · rw [at0_out (x := node vals s) (by omega), at0_out (by simp [neg, GOp.evalR]; omega), neg_zero]

/-- The opposite of the product of an operation and node `q`, in three operations. -/
lemma neg_last {W : Array (Array ℝ)} {q z : ℕ} (hq : q < W.size) (op : GOp)
    (h1 : (op.evalR W).size = z) (h2 : (node W q).size = z) :
    let r := node ([op, .mul W.size q, neg (W.size + 1) z].foldl pushOp W) (W.size + 3 - 1)
    r.size = z ∧ ∀ c < z, at0 r c = -(at0 (op.evalR W) c * at0 (node W q) c) := by
  set U := pushOp W op with hU
  set U' := pushOp U (.mul W.size q) with hU'
  have e1 : node U W.size = op.evalR W := by rw [hU, node_push, ite_eq_left rfl]
  have e2 : node U q = node W q := by rw [hU, node_push, ite_eq_right (by omega)]
  have e : node U' (W.size + 1) = Array.zipWith (· * ·) (op.evalR W) (node W q) := by
    rw [hU', node_push, ite_eq_left (by simp [hU]), GOp.evalR, e1, e2]
  have esz : (node U' (W.size + 1)).size = z := by rw [e]; simp [h1, h2]
  have hn := neg_eval U' (W.size + 1)
  rw [esz] at hn
  have er : node ([op, .mul W.size q, neg (W.size + 1) z].foldl pushOp W) (W.size + 3 - 1) =
      (neg (W.size + 1) z).evalR U' := by
    simp only [List.foldl_cons, List.foldl_nil]
    rw [← hU, ← hU', pushOp, node_push, ite_eq_left (by simp [hU, hU'])]
  simp only [er]
  refine ⟨hn.1, fun c hc => ?_⟩
  rw [hn.2, e, at0_zipWith', ite_eq_left ⟨by rw [h1]; exact hc, by rw [h2]; exact hc⟩]

/-- The nodes of the graph `f` when its input is `X s`. -/
noncomputable abbrev nodes (f : Array GOp) (X : ℝ → Array ℝ) (s : ℝ) : Array (Array ℝ) :=
  gRun f.toList (X s)

section spec

variable {f : Array GOp} {X : ℝ → Array ℝ}

lemma smooth_wf (h : smooth f = true) : GraphProof.wellFormed f = true := by
  simp only [smooth, GraphProof.wellFormed, List.all_eq_true, List.mem_range] at h ⊢
  intro i hi
  have := h i hi
  simp only [opOk, Bool.and_eq_true] at this
  simpa using this.2

lemma smooth_at (h : smooth f = true) {i : ℕ} (hi : i < f.size) :
    opOk i (f.getD i default) = true := by
  simp only [smooth, List.all_eq_true, List.mem_range] at h
  exact h i hi

/-- **One operation**: after the operations of `one`, the last node holds the slopes of the output
of operation `i`. -/
lemma one_spec (hf : smooth f = true) {i : ℕ} (hi : i < f.size)
    (hrec : ∀ s, f.getD i default = .recip s → ∀ c < (node (nodes f X t) s).size,
      at0 (node (nodes f X t) s) c ≠ 0)
    {W : Array (Array ℝ)} {v p z : ℕ → ℕ} (hv : ∀ j ≤ f.size, v j < W.size)
    (hW : ∀ j ≤ f.size, node W (v j) = node (nodes f X t) j) (hp : ∀ j ≤ i, p j < W.size)
    (hz : ∀ j ≤ i, ∀ s, (node (nodes f X s) j).size = z j)
    (hd : ∀ j ≤ i, Slope S t (fun s => node (nodes f X s) j) (node W (p j))) :
    let new := one v p z (v (i + 1)) W.size (f.getD i default)
    1 ≤ new.length ∧ Slope S t (fun s => node (nodes f X s) (i + 1))
      (node (new.foldl pushOp W) (W.size + new.length - 1)) := by
  have hstep : ∀ s, node (nodes f X s) (i + 1) =
      (f.getD i default).evalR (nodes f X s) := fun s =>
    step_gRun (smooth_wf hf) (X s) i hi
  have hok := smooth_at hf hi
  have hme : node W (v (i + 1)) = (f.getD i default).evalR (nodes f X t) := by
    rw [hW _ (by omega), hstep]
  have hvme := hv (i + 1) (by omega)
  simp only [hstep]
  generalize f.getD i default = op at *
  -- the nodes read
  have key : ∀ j ≤ i, node W (v j) = node (nodes f X t) j := fun j hj => hW j (by omega)
  have kv : ∀ j ≤ i, v j < W.size := fun j hj => hv j (by omega)
  cases op <;> simp only [opOk, reads, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and,
    Bool.and_eq_true, Bool.false_and, decide_eq_true_eq, reduceCtorEq] at hok
  case affine s rows b =>
    refine ⟨by simp [one], ?_⟩
    simp only [one, List.foldl_cons, List.foldl_nil, List.length_singleton, Nat.add_sub_cancel,
      node_push, ↓reduceIte, GOp.evalR]
    exact slope_affine (hd s hok) rows b
  case add a b =>
    refine ⟨by simp [one], ?_⟩
    simp only [one, List.foldl_cons, List.foldl_nil, List.length_singleton, Nat.add_sub_cancel,
      node_push, ↓reduceIte, GOp.evalR]
    have ha := hd a hok.1
    have hb := hd b hok.2
    refine slope_zip (hz a hok.1) (hz b hok.2) (· + ·)
      (by simp [ha.1, hb.1, hz a hok.1, hz b hok.2]) fun c hc => ?_
    rw [at0_zipWith', ite_eq_left (by rw [ha.1, hb.1, hz a hok.1, hz b hok.2]; exact hc)]
    exact (ha.2 c).add (hb.2 c)
  case mul a b =>
    refine ⟨by simp [one], ?_⟩
    have ha := hd a hok.1
    have hb := hd b hok.2
    have pa := hp a hok.1
    have pb := hp b hok.2
    have va := kv a hok.1
    have vb := kv b hok.2
    simp only [one, List.foldl_cons, List.foldl_nil, List.length_cons, List.length_nil,
      show W.size + (0 + 1 + 1 + 1) - 1 = W.size + 2 by omega, node_push, Array.size_push,
      GOp.evalR, ↓reduceIte, show W.size ≠ W.size + 1 by omega, show p b ≠ W.size by omega,
      show v a ≠ W.size by omega, key a hok.1, key b hok.2]
    refine slope_zip (hz a hok.1) (hz b hok.2) (· * ·)
      (by simp [ha.1, hb.1, hz a hok.1, hz b hok.2]) fun c hc => ?_
    simp only [at0_zipWith', Array.size_zipWith, ha.1, hb.1, hz a hok.1, hz b hok.2, lt_min_iff, hc,
      and_self, ↓reduceIte]
    exact (ha.2 c).mul (hb.2 c)
  case square s =>
    refine ⟨by simp [one], ?_⟩
    have hs := hd s hok
    have ps := hp s hok
    simp only [one, List.foldl_cons, List.foldl_nil, List.length_cons, List.length_nil,
      show W.size + (0 + 1 + 1) - 1 = W.size + 1 by omega, node_push, Array.size_push,
      GOp.evalR, ↓reduceIte, key s hok]
    refine slope_map (g' := fun c => 2 * at0 (node (nodes f X t) s) c) (hz s hok) hs
      (fun c _ => ?_) (by simp [hs.1, hz s hok]) fun c hc => ?_
    · have := (hasDerivAt_id (at0 (node (nodes f X t) s) c)).mul (hasDerivAt_id _)
      simp only [id_eq, one_mul, mul_one, ← two_mul] at this
      exact this
    · simp only [at0_zipWith', Array.size_zipWith, hs.1, hz s hok, lt_min_iff, hc, and_self,
        ↓reduceIte]
      ring
  case exp s =>
    refine ⟨by simp [one], ?_⟩
    have hs := hd s hok
    simp only [one, List.foldl_cons, List.foldl_nil, List.length_singleton, Nat.add_sub_cancel,
      node_push, ↓reduceIte, GOp.evalR, hme]
    refine slope_map (g' := fun c => Real.exp (at0 (node (nodes f X t) s) c)) (hz s hok) hs
      (fun c _ => Real.hasDerivAt_exp _) (by simp [hs.1, hz s hok]) fun c hc => ?_
    simp only [at0_zipWith', at0_map, Array.size_map, hs.1, hz s hok, hc, and_self, ↓reduceIte]
  case sin s =>
    refine ⟨by simp [one], ?_⟩
    have hs := hd s hok
    have ps := hp s hok
    simp only [one, List.foldl_cons, List.foldl_nil, List.length_cons, List.length_nil,
      show W.size + (0 + 1 + 1) - 1 = W.size + 1 by omega, node_push, Array.size_push,
      GOp.evalR, ↓reduceIte, key s hok, show p s ≠ W.size by omega]
    refine slope_map (g' := fun c => Real.cos (at0 (node (nodes f X t) s) c)) (hz s hok) hs
      (fun c _ => Real.hasDerivAt_sin _) (by simp [hs.1, hz s hok]) fun c hc => ?_
    simp only [at0_zipWith', at0_map, Array.size_map, hs.1, hz s hok, hc, and_self, ↓reduceIte]
  case cos s =>
    refine ⟨by simp [one], ?_⟩
    have hs := hd s hok
    obtain ⟨n1, n2⟩ := neg_last (hp s hok) (.sin (v s)) (z := z s)
      (by simp [GOp.evalR, key s hok, hz s hok]) (by rw [hs.1, hz s hok])
    refine slope_map (g' := fun c => -Real.sin (at0 (node (nodes f X t) s) c)) (hz s hok) hs
      (fun c _ => Real.hasDerivAt_cos _) n1 fun c hc => ?_
    refine (n2 c hc).trans ?_
    simp only [GOp.evalR, key s hok, at0_map, hz s hok, hc, ↓reduceIte]
    ring
  case recip s =>
    refine ⟨by simp [one], ?_⟩
    have hs := hd s hok
    obtain ⟨n1, n2⟩ := neg_last (hp s hok) (.square (v (i + 1))) (z := z s)
      (by simp [GOp.evalR, hme, hz s hok]) (by rw [hs.1, hz s hok])
    refine slope_map (g' := fun c => -((at0 (node (nodes f X t) s) c) ^ 2)⁻¹) (hz s hok) hs
      (fun c hc => ?_) n1 fun c hc => ?_
    · simpa only [one_div] using hasDerivAt_inv (hrec s rfl c (by rw [hz s hok]; exact hc))
    · refine (n2 c hc).trans ?_
      simp only [GOp.evalR, hme, at0_map, Array.size_map, hz s hok, hc, ↓reduceIte]
      ring

/-- **The operations of `go` compute the derivative of the output of the graph `f`**, when its input
`X s` moves with a slope at time `t`: the nodes of `f` at time `t` are the nodes from `v` on. -/
theorem go_spec (hf : smooth f = true)
    (hrec : ∀ i < f.size, ∀ s, f.getD i default = .recip s → ∀ c < (node (nodes f X t) s).size,
      at0 (node (nodes f X t) s) c ≠ 0) {v : ℕ} :
    ∀ (ops : List GOp) (i : ℕ) (pos z : Array ℕ) (W : Array (Array ℝ)),
      f.toList.drop i = ops → i ≤ f.size → v + f.size < W.size →
      (∀ j ≤ f.size, node W (v + j) = node (nodes f X t) j) →
      pos.size = i + 1 → z.size = i + 1 → (∀ j ≤ i, pos.getD j 0 < W.size) →
      (∀ j ≤ i, ∀ s, (node (nodes f X s) j).size = z.getD j 0) →
      (∀ j ≤ i, Slope S t (fun s => node (nodes f X s) j) (node W (pos.getD j 0))) →
      let r := go v ops i W.size pos z
      (r.1.foldl pushOp W).size = r.2.2 ∧ r.2.1 < r.2.2 ∧
        Slope S t (fun s => node (nodes f X s) f.size) (node (r.1.foldl pushOp W) r.2.1)
  | [], i, pos, z, W, h, hi, _, _, _, _, hp, _, hd => by
    have : i = f.size := by
      have := congrArg List.length h
      simp at this; omega
    subst this
    exact ⟨rfl, hp _ le_rfl, hd _ le_rfl⟩
  | op :: ops, i, pos, z, W, h, hi, hv, hW, hpos, hzs, hp, hz, hd => by
    have hi' : i < f.size := by
      by_contra hc
      rw [List.drop_eq_nil_of_le (by simp; omega)] at h
      cases h
    have hop : f.getD i default = op := by
      have := congrArg (·[0]?) h
      simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero,
        Array.getElem?_toList] at this
      rw [Array.getD_eq_getD_getElem?, this, Option.getD_some]
    have hone := one_spec (S := S) (t := t) (X := X) hf hi' (hrec i hi') (W := W) (v := (v + ·))
      (p := (pos.getD · 0)) (z := (z.getD · 0)) (fun j hj => by omega) hW hp hz hd
    have hok := smooth_at hf hi'
    rw [hop] at hone hok
    set new := one (v + ·) (pos.getD · 0) (z.getD · 0) (v + (i + 1)) W.size op with hnew
    obtain ⟨hl, hs⟩ := hone
    obtain ⟨n1, n2⟩ := foldl_node new W
    have gp : ∀ (a : Array ℕ) (x j : ℕ), (a.push x).getD j 0 = if j = a.size then x else
        a.getD j 0 := fun a x j => by
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]; split_ifs <;> rfl
    have := go_spec hf hrec (v := v) ops (i + 1) (pos.push (W.size + new.length - 1))
      (z.push (sizeOf (z.getD · 0) op)) (new.foldl pushOp W)
      (by rw [← List.drop_drop, h, List.drop_one, List.tail_cons]) hi' (by rw [n1]; omega)
      (fun j hj => by rw [n2 _ (by omega)]; exact hW j hj) (by simp [hpos]) (by simp [hzs])
      (fun j hj => by
        rw [gp, n1]
        split_ifs with hc
        · omega
        · have := hp j (by omega); omega)
      (fun j hj s => by
        rw [gp]
        split_ifs with hc
        · obtain rfl : j = i + 1 := by omega
          rw [step_gRun (smooth_wf hf) (X s) i hi', hop, evalR_size hok]
          exact sizeOf_congr hok fun j hj => hz j hj s
        · exact hz j (by omega) s)
      fun j hj => by
        rw [gp]
        split_ifs with hc
        · obtain rfl : j = i + 1 := by omega
          exact hs
        · rw [n2 _ (hp j (by omega))]; exact hd j (by omega)
    rw [n1] at this
    simpa only [go, List.foldl_append] using this

/-- **The nodes of a smooth graph move without jumps** when its input does. -/
theorem continuous_node (hf : smooth f = true) {n : ℕ} (hn : ∀ s, (X s).size = n)
    (hrec : ∀ i < f.size, ∀ s, f.getD i default = .recip s → ∀ c < (node (nodes f X t) s).size,
      at0 (node (nodes f X t) s) c ≠ 0)
    (hX : ∀ c, ContinuousWithinAt (fun s => at0 (X s) c) S t) :
    ∀ i ≤ f.size, (∃ m, ∀ s, (node (nodes f X s) i).size = m) ∧
      ∀ c, ContinuousWithinAt (fun s => at0 (node (nodes f X s) i) c) S t := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases i with _ | i
    · have h0 : ∀ s, node (nodes f X s) 0 = X s := fun s =>
        ((foldl_node f.toList #[X s]).2 0 (by simp)).trans (by simp [node])
      simp only [h0]
      exact ⟨⟨n, hn⟩, hX⟩
    · have hstep : ∀ s, node (nodes f X s) (i + 1) =
          (f.getD i default).evalR (nodes f X s) := fun s =>
        step_gRun (smooth_wf hf) (X s) i hi
      have hok := smooth_at hf hi
      have hr := hrec i hi
      simp only [hstep]
      generalize f.getD i default = op at *
      have cmap : ∀ (s : ℕ) (g : ℝ → ℝ), s ≤ i →
          (∀ c < (node (nodes f X t) s).size, ContinuousAt g (at0 (node (nodes f X t) s) c)) →
          (∃ m, ∀ r, ((node (nodes f X r) s).map g).size = m) ∧
          ∀ c, ContinuousWithinAt (fun r => at0 ((node (nodes f X r) s).map g) c) S t := by
        intro s g hs hg
        obtain ⟨⟨m, hm⟩, hc⟩ := ih s (by omega) (by omega)
        refine ⟨⟨m, fun r => by simp [hm]⟩, fun c => ?_⟩
        simp only [at0_map, hm] at hg ⊢
        split_ifs with h
        · exact ContinuousAt.comp_continuousWithinAt (f := fun r => at0 (node (nodes f X r) s) c)
            (hg c h) (hc c)
        · exact continuousWithinAt_const
      have czip : ∀ (a b : ℕ) (g : ℝ → ℝ → ℝ), a ≤ i → b ≤ i →
          (∀ A B : ℝ → ℝ, ContinuousWithinAt A S t → ContinuousWithinAt B S t →
            ContinuousWithinAt (fun r => g (A r) (B r)) S t) →
          (∃ m, ∀ r, (Array.zipWith g (node (nodes f X r) a) (node (nodes f X r) b)).size = m) ∧
          ∀ c, ContinuousWithinAt (fun r =>
            at0 (Array.zipWith g (node (nodes f X r) a) (node (nodes f X r) b)) c) S t := by
        intro a b g ha hb hg
        obtain ⟨⟨m, hm⟩, hc⟩ := ih a (by omega) (by omega)
        obtain ⟨⟨m', hm'⟩, hc'⟩ := ih b (by omega) (by omega)
        refine ⟨⟨min m m', fun r => by simp [hm, hm']⟩, fun c => ?_⟩
        simp only [at0_zipWith', hm, hm']
        split_ifs
        · exact hg _ _ (hc c) (hc' c)
        · exact continuousWithinAt_const
      cases op <;> simp only [opOk, reads, List.all_cons, List.all_nil, Bool.and_true,
        Bool.true_and, Bool.and_eq_true, Bool.false_and, decide_eq_true_eq, reduceCtorEq] at hok <;>
        simp only [GOp.evalR]
      case affine s rows b =>
        refine ⟨⟨min rows.size b.size, fun r => by simp⟩, fun c => ?_⟩
        simp only [at0_zipWith, sdotR_eq]
        split_ifs with hc
        · refine continuousWithinAt_const.add ?_
          induction rows[c].toList with
          | nil => simpa using continuousWithinAt_const
          | cons p ps ihp =>
            simp only [List.map_cons, List.sum_cons]
            exact (continuousWithinAt_const.mul ((ih s (by omega) (by omega)).2 p.1)).add ihp
        · exact continuousWithinAt_const
      case add a b => exact czip a b _ hok.1 hok.2 fun _ _ hA hB => hA.add hB
      case mul a b => exact czip a b _ hok.1 hok.2 fun _ _ hA hB => hA.mul hB
      case square s => exact cmap s _ hok fun _ _ => (continuous_id.mul continuous_id).continuousAt
      case exp s => exact cmap s _ hok fun _ _ => Real.continuous_exp.continuousAt
      case sin s => exact cmap s _ hok fun _ _ => Real.continuous_sin.continuousAt
      case cos s => exact cmap s _ hok fun _ _ => Real.continuous_cos.continuousAt
      case recip s =>
        exact cmap s _ hok fun c hc => continuousAt_const.div continuousAt_id (hr s rfl c hc)

end spec

end Tangent

end NeuralNet

end Englib
