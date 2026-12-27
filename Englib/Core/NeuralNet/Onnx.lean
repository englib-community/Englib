/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Onnx.Defs
public import Englib.Core.NeuralNet.GraphProof

/-!
# Operators of ONNX, and the network graphs that compute them

ONNX (https://onnx.ai) is the exchange format of trained networks. This module gives the meaning,
over the real numbers, of the operators that Englib takes from such a file, written as the public
operator specification writes them (https://onnx.ai/onnx/operators/, operator sets 7 to 28), and
proves that the network graphs of `Englib.Core.NeuralNet.Graph` that the checks use compute the
same values. Reading the file itself is `Englib.Core.NeuralNet.OnnxFile`.

**The model.** A tensor is the vector of its entries in row-major order; shapes are in the
operations.
* `Gemm`: `Y = α A' B' + β C`, `Y_ij = α Σ_l A'_il B'_lj + β C_ij`, with `A'` the input, or its
  transpose, and `C` broadcast; `MatMul` with a constant is the case `α = 1`, `β = 0`.
* `Lin`: `Y_r = s_r X_r + t_r` with broadcasting of the three: `Add`, `Sub`, `Mul`, `Div` with a
  constant, `Neg`, and `BatchNormalization` at inference (see `Englib.Core.NeuralNet.OnnxFile` for
  the square root in its factor).
* `Conv`: `Y[o, y, x] = b_o + Σ_c Σ_i Σ_j K[o, c, i, j] · X[g + c, y s_h + i d_h − p_h,
  x s_w + j d_w − p_w]`, `g` the first channel of the group of `o`, the entries outside the image
  counted as 0: a cross-correlation, as in the specification, with strides, dilations, groups and
  zero padding. An average pooling is a convolution with equal weights.
* `pool`: the maximum over the entries of a window that lie in the image.
* `Relu`, `LeakyRelu`, `Sigmoid`, `Tanh`, `Softmax` of a vector, and the sum of two tensors.

## Main definitions

* `Onnx.Op`, `Onnx.Op.evalR`: an operation and its value.
* `Onnx.run`: the values of all the nodes of a network.
* `Onnx.Part`, `Onnx.namedR`: networks side by side, and the values that a property names.
* `Onnx.graphOf`: all of it as one graph.

## Main statements

* `Onnx.Op.toG_eval`: **the graph operation has the value of the ONNX operator**.
* `Onnx.run_eq`: **the network graph has the values of the ONNX network**, node by node.
* `Onnx.graphOf_eval`: the graph of several networks gives the values that the property names.

## Implementation notes

The network means its value over the real numbers, with the exact values of the weights of the file.
A runtime computes in floating point and rounds.

## References

* The Open Neural Network Exchange, operator specification, https://onnx.ai/onnx/operators/.

## Tags

ONNX, neural network, convolution, broadcasting, operator semantics

## Summary

- Contents: the operators of ONNX over the real numbers, and the network graphs that compute them
- Results: **the graph that is checked has, node by node, the values of the network of the file**
-/

@[expose] public section

noncomputable section

namespace Englib

namespace NeuralNet

namespace Onnx

open Finset
open GraphProof (wellFormed step_gRun node_push foldl_node sdotR_eq)

/-! ### The meaning of the operators -/

/-- `Y_ij = α Σ_l A'_il B'_lj + β C_ij`, entry `r = i n + j`. -/
def Gemm.evalR (p : Gemm) (x : Array ℝ) : Array ℝ :=
  (Array.range (p.m * p.n)).map fun r =>
    (p.al : ℝ) * (∑ l ∈ range p.k, at0 x (p.ia (r / p.n) l) * (at0 p.B (p.ib l (r % p.n)) : ℚ)) +
      p.be * (at0 p.C (bcast [p.m, p.n] p.cs r) : ℚ)

/-- `Y_r = s_r X_r + t_r`, with broadcasting. -/
def Lin.evalR (p : Lin) (x : Array ℝ) : Array ℝ :=
  (Array.range (card p.out)).map fun r =>
    ((at0 p.s (bcast p.out p.ss r) : ℚ) : ℝ) * at0 x (bcast p.out p.xs r) +
      (at0 p.t (bcast p.out p.ts r) : ℚ)

/-- Entry `(i, j)` of the window at `(y, x)` in channel `c`, 0 in the padding. -/
def Win.at (p : Win) (v : Array ℝ) (c y x i j : ℕ) : ℝ :=
  if p.inside y x i j then at0 v (p.pos c y x i j) else 0

/-- `Y[o, y, x] = b_o + Σ_c Σ_i Σ_j K[o, c, i, j] · X[g + c, (i, j) in the window at (y, x)]`, with
`g` the first input channel of the group of `o`. -/
def Conv.evalR (p : Conv) (v : Array ℝ) : Array ℝ :=
  (Array.range (p.O * (p.oH * p.oW))).map fun r =>
    let o := r / (p.oH * p.oW)
    let y := r / p.oW % p.oH
    let x := r % p.oW
    ((at0 p.b o : ℚ) : ℝ) + ∑ c ∈ range p.C, ∑ i ∈ range p.kh, ∑ j ∈ range p.kw,
      ((at0 p.K (((o * p.C + c) * p.kh + i) * p.kw + j) : ℚ) : ℝ) *
        p.at v (o / p.Og * p.C + c) y x i j

/-- **The meaning of an operation**: its output, over the real numbers, from the vectors of the
nodes before it. For `pool`, see `gmaxR_group`. -/
def Op.evalR (vals : Array (Array ℝ)) : Op → Array ℝ
  | .gemm s p => p.evalR (node vals s)
  | .lin s p => p.evalR (node vals s)
  | .conv s p => p.evalR (node vals s)
  | .pick s ix t => (Array.range ix.size).map fun k =>
    match ix.getD k none with
    | some j => at0 (node vals s) j
    | none => ((at0 t k : ℚ) : ℝ)
  | .pool s c p =>
    (Array.range (c * (p.oH * p.oW))).map fun r => gmaxR (node vals s) (p.group r)
  | .relu s => (node vals s).map (max 0)
  | .leaky s a => (node vals s).map (leakyRR a)
  | .add a b => Array.zipWith (· + ·) (node vals a) (node vals b)
  | .sigmoid s => (node vals s).map sigR
  | .tanh s => (node vals s).map Real.tanh
  | .softmax s => softR (node vals s)

/-- The vectors of all the nodes: the input, then each operation in turn. -/
def run (ops : List Op) (x : Array ℝ) : Array (Array ℝ) :=
  ops.foldl (fun vals op => vals.push (op.evalR vals)) #[x]

/-! ### The graph operations compute them -/

lemma range_ext {N : ℕ} {f g : ℕ → ℝ} (h : ∀ r < N, f r = g r) :
    (Array.range N).map f = (Array.range N).map g := by
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.size_map, Array.size_range] at h1
    simpa using h i h1

lemma affine_range (vals : Array (Array ℝ)) (s N : ℕ) (f : ℕ → Array (ℕ × ℚ)) (g : ℕ → ℚ) :
    GOp.evalR vals (.affine s ((Array.range N).map f) ((Array.range N).map g)) =
      (Array.range N).map fun r => (g r : ℝ) + sdotR (f r) (node vals s) := by
  simp only [GOp.evalR]
  apply Array.ext
  · simp
  · intro i h1 h2; simp

lemma rowOf_eval (n : ℕ) (ix : ℕ → ℕ) (w : ℕ → ℚ) (x : Array ℝ) :
    sdotR (rowOf n ix w) x = ∑ l ∈ range n, (w l : ℝ) * at0 x (ix l) := by
  rw [sdotR_eq, rowOf, Array.toList_filterMap, Array.toList_range]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filterMap_append, List.map_append, List.sum_append, ih,
      sum_range_succ]
    by_cases h : w n = 0 <;> simp [h]

/-- A sum over `a b` indices as a double sum. -/
lemma sum_range_mul' (a b : ℕ) (f : ℕ → ℝ) :
    ∑ l ∈ range (a * b), f l = ∑ i ∈ range a, ∑ j ∈ range b, f (i * b + j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

lemma scaled_eq (a x : ℚ) : scaled a x = a * x := by
  unfold scaled; split_ifs with h <;> simp [h]

theorem Gemm.toG_eval (vals : Array (Array ℝ)) (s : ℕ) (p : Gemm) :
    (p.toG s).evalR vals = p.evalR (node vals s) := by
  unfold Gemm.toG Gemm.evalR
  simp only [scaled_eq]
  rw [affine_range]
  refine range_ext fun r _ => ?_
  rw [rowOf_eval, add_comm, mul_sum]
  congr 1
  · refine sum_congr rfl fun l _ => ?_
    push_cast; ring
  · simp [bcast]

theorem Lin.toG_eval (vals : Array (Array ℝ)) (s : ℕ) (p : Lin) :
    (p.toG s).evalR vals = p.evalR (node vals s) := by
  unfold Lin.toG Lin.evalR
  dsimp only
  rw [affine_range]
  refine range_ext fun r _ => ?_
  rw [rowOf_eval, add_comm]
  simp [bcast]

theorem Conv.toG_eval (vals : Array (Array ℝ)) (s : ℕ) (p : Conv) :
    (p.toG s).evalR vals = p.evalR (node vals s) := by
  unfold Conv.toG Conv.evalR
  dsimp only
  rw [affine_range]
  refine range_ext fun r _ => ?_
  rw [rowOf_eval, sum_range_mul']
  congr 1
  refine sum_congr rfl fun c _ => ?_
  rw [sum_range_mul']
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have hi := mem_range.1 hi
  have hj := mem_range.1 hj
  have hij : i * p.kw + j < p.kh * p.kw := by nlinarith
  have e1 : (c * (p.kh * p.kw) + (i * p.kw + j)) / (p.kh * p.kw) = c := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hij, Nat.zero_add]
  have e2 : (c * (p.kh * p.kw) + (i * p.kw + j)) % p.kw = j := by
    rw [show c * (p.kh * p.kw) + (i * p.kw + j) = j + p.kw * (c * p.kh + i) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  have e3 : (c * (p.kh * p.kw) + (i * p.kw + j)) / p.kw % p.kh = i := by
    rw [show c * (p.kh * p.kw) + (i * p.kw + j) = j + p.kw * (i + p.kh * c) by ring,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  have e4 : r / (p.oH * p.oW) * (p.C * (p.kh * p.kw)) + (c * (p.kh * p.kw) + (i * p.kw + j)) =
      ((r / (p.oH * p.oW) * p.C + c) * p.kh + i) * p.kw + j := by ring
  rw [e1, e2, e3, e4]
  unfold Win.at
  split_ifs <;> simp

/-- **The graph operation has the value of the ONNX operator.** -/
theorem Op.toG_eval (vals : Array (Array ℝ)) (op : Op) : op.toG.evalR vals = op.evalR vals := by
  cases op with
  | gemm s p => exact p.toG_eval vals s
  | lin s p => exact p.toG_eval vals s
  | conv s p => exact p.toG_eval vals s
  | pick s ix t =>
    simp only [Op.toG, GOp.evalR, Op.evalR]
    apply Array.ext
    · simp
    · intro i h1 h2
      have hi : i < ix.size := by simpa using h2
      simp only [Array.getElem_zipWith, Array.getElem_map, Array.getElem_range,
        Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
      cases ix[i] <;> simp [sdotR]
  | pool s c p =>
    simp only [Op.toG, GOp.evalR, Op.evalR, Array.map_map]
    rfl
  | _ => rfl

/-- **The network graph has the values of the ONNX network**, node by node. -/
theorem run_eq (ops : List Op) (x : Array ℝ) : gRun (ops.map Op.toG) x = run ops x := by
  unfold gRun run
  rw [List.foldl_map]
  simp only [Op.toG_eval]

/-- **A max pooling gives the greatest entry of its window that lies in the image**: at least every
one, and one of them, when there is one. -/
theorem gmaxR_group (x : Array ℝ) (p : Win) (r : ℕ) (h : (p.group r).toList ≠ []) :
    (∀ j ∈ p.group r, at0 x j ≤ gmaxR x (p.group r)) ∧
      ∃ j ∈ (p.group r).toList, gmaxR x (p.group r) = at0 x j :=
  ⟨fun _ hj => GraphProof.le_gmaxR x hj, GraphProof.gmaxR_mem x h⟩

/-! ### Several networks side by side -/

/-- The input vector of a network, from the vector of all the inputs. -/
def Part.input (p : Part) (x : Array ℝ) : Array ℝ := p.ins.map (at0 x)

/-- The first `m` entries of node `s` of a run, for `q = (s, m)`. -/
def valsOf (R : Array (Array ℝ)) (q : ℕ × ℕ) : List ℝ :=
  (List.range q.2).map fun k => at0 (node R q.1) k

/-- **The values that a property names**, one after the other: for each network, in order, those of
its nodes `outs` when it runs on its part of the inputs `x`. -/
def namedR (ps : List Part) (x : Array ℝ) : List ℝ :=
  ps.flatMap fun p => p.outs.flatMap (valsOf (run p.ops.toList (p.input x)))

lemma reads_toG (op : Op) : NeuralNet.reads op.toG = op.reads := by cases op <;> rfl

lemma reads_shift (d : ℕ) (op : Op) : (op.shift d).reads = op.reads.map (d + ·) := by
  cases op <;> rfl

lemma shift_eval (d : ℕ) (op : Op) {vals vals' : Array (Array ℝ)}
    (h : ∀ s ∈ op.reads, node vals (d + s) = node vals' s) :
    (op.shift d).evalR vals = op.evalR vals' := by
  cases op <;> simp only [Op.reads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h <;> simp only [Op.shift, Op.evalR, h]

/-- Every operation reads nodes before its own. -/
def Wf (ops : List Op) : Prop := ∀ i, ∀ h : i < ops.length, ∀ s ∈ ops[i].reads, s ≤ i

lemma wf_of_check {ops : List Op} (h : wellFormed (ops.map Op.toG).toArray = true) : Wf ops := by
  simp only [wellFormed, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  intro i hi s hs
  refine h i (by simpa using hi) s ?_
  have : (ops.map Op.toG).toArray.getD i default = ops[i].toG := by
    simp [Array.getD_eq_getD_getElem?, List.getElem?_eq_getElem hi]
  rw [this, reads_toG]; exact hs

lemma check_of_wf {ops : List Op} (h : Wf ops) : wellFormed (ops.map Op.toG).toArray = true := by
  simp only [wellFormed, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  intro i hi s hs
  have hi' : i < ops.length := by simpa using hi
  have : (ops.map Op.toG).toArray.getD i default = ops[i].toG := by
    simp [Array.getD_eq_getD_getElem?, List.getElem?_eq_getElem hi']
  rw [this, reads_toG] at hs
  exact h i hi' s hs

lemma run_step {ops : List Op} (h : Wf ops) (x : Array ℝ) (i : ℕ) (hi : i < ops.length) :
    node (run ops x) (i + 1) = ops[i].evalR (run ops x) := by
  have := step_gRun (check_of_wf h) x i (by simpa using hi)
  rw [show (ops.map Op.toG).toArray.toList = ops.map Op.toG from rfl, run_eq] at this
  rw [this]
  have : (ops.map Op.toG).toArray.getD i default = ops[i].toG := by
    simp [Array.getD_eq_getD_getElem?, List.getElem?_eq_getElem hi]
  rw [this, Op.toG_eval]

lemma run_zero (ops : List Op) (x : Array ℝ) : node (run ops x) 0 = x := by
  rw [← run_eq]
  exact ((foldl_node (ops.map Op.toG) #[x]).2 0 (by simp)).trans (by simp [node])

/-- `L` stands in `A` from position `d` on. -/
def At (A : List Op) (d : ℕ) (L : List Op) : Prop :=
  ∀ i, ∀ h : i < L.length, ∃ h' : d + i < A.length, A[d + i] = L[i]

lemma At.append {A L M : List Op} {d : ℕ} (h : At A d (L ++ M)) :
    At A d L ∧ At A (d + L.length) M := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨h1, h2⟩ := h i (by rw [List.length_append]; omega)
    exact ⟨h1, by rw [h2, List.getElem_append_left hi]⟩
  · obtain ⟨h1, h2⟩ := h (L.length + i) (by rw [List.length_append]; omega)
    refine ⟨by omega, ?_⟩
    simp only [Nat.add_assoc]
    rw [h2, List.getElem_append_right (by omega)]
    simp

lemma At.cons {A M : List Op} {d : ℕ} {op : Op} (h : At A d (op :: M)) :
    (∃ h' : d < A.length, A[d] = op) ∧ At A (d + 1) M := by
  obtain ⟨h1, h2⟩ := At.append (L := [op]) h
  exact ⟨by simpa using h1 0 (by simp), by simpa using h2⟩

lemma at0_array {α : Type} [Zero α] (l : List α) (k : ℕ) : at0 l.toArray k = l.getD k 0 := by
  simp [at0, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

section Merge

variable {A : List Op} (hA : Wf A) (x : Array ℝ)

include hA in
lemma node_at {d : ℕ} {op : Op} (h : ∃ h' : d < A.length, A[d] = op) :
    node (run A x) (d + 1) = op.evalR (run A x) := by
  obtain ⟨h1, rfl⟩ := h
  exact run_step hA x d h1

include hA in
/-- A network of the merged graph has the values of its own run. -/
lemma part_run {d : ℕ} {p : Part}
    (h : At A d (.pick 0 (p.ins.map some) #[] :: p.ops.toList.map (·.shift (d + 1)))) :
    ∀ s ≤ p.ops.size, node (run A x) (d + 1 + s) = node (run p.ops.toList (p.input x)) s := by
  obtain ⟨h1, h2⟩ := h.cons
  have hw : Wf p.ops.toList := by
    intro i hi s hs
    obtain ⟨h3, h4⟩ := h2 i (by simpa using hi)
    have := hA (d + 1 + i) h3 (d + 1 + s) (by
      rw [h4, List.getElem_map, reads_shift]
      exact List.mem_map.2 ⟨s, hs, rfl⟩)
    omega
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs
    rcases s with _ | s
    · rw [Nat.add_zero, node_at hA x h1, run_zero]
      simp only [Op.evalR, run_zero, Part.input]
      apply Array.ext
      · simp
      · intro i h3 h4
        have hi : i < p.ins.size := by simpa using h4
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]
    · have hs' : s < p.ops.toList.length := by simpa using hs
      obtain ⟨h3, h4⟩ := h2 s (by simpa using hs)
      rw [← Nat.add_assoc, run_step hA x _ h3, h4, List.getElem_map, run_step hw _ s hs']
      exact shift_eval _ _ fun t ht => ih t (by have := hw s hs' t ht; omega)
        (by have := hw s hs' t ht; omega)

include hA in
lemma layParts_eval : ∀ (ps : List Part) (d : ℕ), At A d (layParts d ps).1 →
    (∀ p ∈ ps, ∀ q ∈ p.outs, q.1 ≤ p.ops.size) →
    (layParts d ps).2.flatMap (valsOf (run A x)) = namedR ps x
  | [], _, _, _ => rfl
  | p :: ps, d, h, ho => by
    simp only [layParts] at h ⊢
    obtain ⟨h1, h2⟩ := At.append h
    have ih := layParts_eval ps (d + 1 + p.ops.size) (by
      convert h2 using 1; simp; omega) fun q hq => ho q (List.mem_cons_of_mem _ hq)
    have hp := part_run hA x h1
    rw [List.flatMap_append, ih, List.flatMap_map]
    simp only [namedR, List.flatMap_cons]
    congr 1
    refine List.flatMap_congr fun q hq => ?_
    simp only [valsOf]
    rw [hp q.1 (ho p (List.mem_cons_self ..) q hq)]

/-- The vector of a `placeOp`. -/
lemma placeOp_eval (n o : ℕ) (q : ℕ × ℕ) (R : Array (Array ℝ)) :
    ((placeOp n o q.1 q.2).evalR R).size = n ∧ ∀ k < n, at0 ((placeOp n o q.1 q.2).evalR R) k =
      if o ≤ k ∧ k < o + q.2 then (valsOf R q).getD (k - o) 0 else 0 := by
  simp only [placeOp, Op.evalR]
  refine ⟨by simp, fun k hk => ?_⟩
  rw [at0_rangeMap]
  simp only [Array.size_map, Array.size_range, hk, ite_true, Array.getD_eq_getD_getElem?,
    Array.getElem?_map, Array.getElem?_range, Option.map_some, Option.getD_some]
  split_ifs with h
  · have : k - o < q.2 := by omega
    simp [valsOf, List.getD_eq_getElem?_getD, this]
  · simp [at0]

include hA in
lemma joinOps_eval (n : ℕ) : ∀ (qs : List (ℕ × ℕ)) (d : ℕ) (acc : List ℝ),
    At A d (joinOps n d acc.length qs) → acc.length + total qs ≤ n →
    (node (run A x) d).size = n → (∀ k < n, at0 (node (run A x) d) k = acc.getD k 0) →
    ∀ k < n, at0 (node (run A x) (d + (joinOps n d acc.length qs).length)) k =
      (acc ++ qs.flatMap (valsOf (run A x))).getD k 0
  | [], d, acc, _, _, _, h => by simpa [joinOps] using h
  | q :: qs, d, acc, hat, hn, hs, h => by
    simp only [joinOps] at hat ⊢
    obtain ⟨h1, h2⟩ := hat.cons
    obtain ⟨h3, h4⟩ := h2.cons
    have hl : (valsOf (run A x) q).length = q.2 := by simp [valsOf]
    have ht : total (q :: qs) = q.2 + total qs := by simp [total]
    obtain ⟨e1, e2⟩ := placeOp_eval n acc.length q (run A x)
    have v1 := node_at hA x h1
    have v2 := node_at hA x h3
    simp only [Op.evalR] at v2
    have key := joinOps_eval n qs (d + 2) (acc ++ valsOf (run A x) q)
      (by simpa [hl] using h4) (by rw [List.length_append, hl]; omega)
      (by rw [show d + 2 = d + 1 + 1 from rfl, v2, Array.size_zipWith, hs, v1, e1, min_self]) ?_
    · intro k hk
      have := key k hk
      rw [List.length_append, hl] at this
      rw [List.length_cons, List.length_cons, show d + ((joinOps n (d + 2) (acc.length + q.2)
        qs).length + 1 + 1) = d + 2 + (joinOps n (d + 2) (acc.length + q.2) qs).length by omega,
        this, List.flatMap_cons, List.append_assoc]
    · intro k hk
      rw [show d + 2 = d + 1 + 1 from rfl, v2, at0_zipWith', hs, v1, e1, ite_eq_left ⟨hk, hk⟩, h k
        hk, e2 k hk]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
      rcases lt_or_ge k acc.length with hk' | hk'
      · simp [hk', not_le.2 hk']
      · rw [List.getElem?_eq_none hk']
        by_cases h5 : k < acc.length + q.2
        · simp [hk', h5, not_lt.2 hk']
        · rw [List.getElem?_eq_none (by rw [hl]; omega)]
          simp [h5, not_lt.2 hk']

end Merge

lemma namedR_length (ps : List Part) (x : Array ℝ) :
    (namedR ps x).length = total (ps.flatMap (·.outs)) := by
  simp only [namedR, total]
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.map_append, List.sum_append]
    congr 1
    induction p.outs with
    | nil => rfl
    | cons q qs ih2 => simp [valsOf, List.length_append, ih2]

lemma layParts_total : ∀ (ps : List Part) (d : ℕ),
    total (layParts d ps).2 = total (ps.flatMap (·.outs))
  | [], _ => rfl
  | p :: ps, d => by
    have := layParts_total ps (d + 1 + p.ops.size)
    simp only [total] at this ⊢
    simp only [layParts, List.map_append, List.sum_append, this, List.flatMap_cons, List.map_map]
    rfl

/-- **The merged graph gives the values that the property names**: entry `k` of its last node is
entry `k` of `namedR`. -/
theorem merge_eval {ps : List Part} (hw : Wf (merge ps))
    (ho : ∀ p ∈ ps, ∀ q ∈ p.outs, q.1 ≤ p.ops.size) (x : Array ℝ) :
    ∀ k < total (ps.flatMap (·.outs)),
      at0 (node (run (merge ps) x) (merge ps).length) k = (namedR ps x).getD k 0 := by
  intro k hk
  have hlen := layParts_total ps 0
  have hself : At (merge ps) 0 (merge ps) := fun i hi => ⟨by omega, by simp⟩
  have hm : merge ps = match (layParts 0 ps).2 with
    | [] => (layParts 0 ps).1
    | q :: qs => (layParts 0 ps).1 ++ placeOp (total (layParts 0 ps).2) 0 q.1 q.2 ::
      joinOps (total (layParts 0 ps).2) ((layParts 0 ps).1.length + 1) q.2 qs := rfl
  rcases hq : (layParts 0 ps).2 with _ | ⟨q, qs⟩
  · rw [hq] at hlen
    rw [← hlen] at hk
    simp [total] at hk
  · rw [hq] at hm
    dsimp only at hm
    generalize merge ps = A at hw hself hm ⊢
    set L := (layParts 0 ps).1 with hL
    set n := total (q :: qs) with hn
    have hself' := hself
    rw [show At A 0 A ↔ At A 0 (L ++ placeOp n 0 q.1 q.2 :: joinOps n (L.length + 1) q.2 qs) by
      rw [← hm]] at hself'
    obtain ⟨h1, h2⟩ := At.append hself'
    rw [Nat.zero_add] at h2
    obtain ⟨h3, h4⟩ := h2.cons
    have hl : (valsOf (run A x) q).length = q.2 := by simp [valsOf]
    obtain ⟨e1, e2⟩ := placeOp_eval n 0 q (run A x)
    have v1 := node_at hw x h3
    have key := joinOps_eval hw x n qs (L.length + 1) (valsOf (run A x) q) (by rw [hl]; exact h4)
      (by rw [hl, hn]; simp [total]) (by rw [v1, e1]) (fun k hk => by
        rw [v1, e2 k hk]
        split_ifs with h5
        · simp
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hl]; omega)]; rfl) k
      (by rw [hq] at hlen; rw [hn, hlen]; exact hk)
    have hA : A.length = L.length + 1 + (joinOps n (L.length + 1) q.2 qs).length := by
      rw [hm]; simp; omega
    rw [hl] at key
    rw [hA, key]
    have := layParts_eval hw x ps 0 (hL ▸ h1) ho
    rw [hq, List.flatMap_cons] at this
    rw [this]

/-- **The graph of a property gives the values that it names.** The networks run side by side on
their parts of the input vector `x` of `n` entries. -/
theorem graphOf_eval {n : ℕ} {ps : List Part} (hw : Wf (graphOf n ps))
    (ho : ∀ p ∈ ps, ∀ q ∈ p.outs, q.1 ≤ p.ops.size) {x : Array ℝ} (hx : x.size = n) :
    ∀ k < total (ps.flatMap (·.outs)),
      at0 (gEval ((graphOf n ps).map Op.toG) x) k = (namedR ps x).getD k 0 := by
  have hg : gEval ((graphOf n ps).map Op.toG) x =
      node (run (graphOf n ps) x) (graphOf n ps).length := by
    rw [gEval, run_eq, List.length_map]
  rw [hg]
  unfold graphOf at hw ⊢
  split at hw
  · next p =>
    split_ifs at hw ⊢ with hp
    · simp only [Part.plain, Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨h1, h2⟩ := hp
      obtain ⟨q, hq, hqs⟩ := List.map_eq_singleton_iff.1 h2
      have hi : p.input x = x := by
        rw [Part.input, h1]
        apply Array.ext
        · simp [hx]
        · intro i h3 h4; simp [at0, h4]
      intro k hk
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hq, total, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hk
      simp only [namedR, List.flatMap_cons, List.flatMap_nil, List.append_nil, hq, hi, valsOf,
        hqs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
        Option.map_some, Option.getD_some, Array.length_toList]
    · exact merge_eval hw ho x
  · exact merge_eval hw ho x

end Onnx

end NeuralNet

end Englib

