/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Control.NeuralLoop.Plant.Defs
public import Englib.Control.NeuralLoop
public import Englib.Core.NeuralNet.Tangent

/-!
# A nonlinear plant steered by a neural network, at every step

The plant of `Englib.Control.NeuralLoop` is linear. Here its next state is given by any formula made
of the operations of network graphs: products of states, sines, exponentials, quotients.

**The loop.** `x⁺ = F(x, u + v) + w` with `u = net(x + e)`, for any disturbance `w`, error `v` of
the command and error `e` of the measure within their bounds. The formula `F` comes after the
controller in one graph (`Plant.ops`), so that the same proofs hold: the bounds go back through the
plant and then through the controller, and see that the command depends on the state.

## Main definitions

* `NeuralLoop.Plant.Next`: `x'` may be the state after `x`.

## Main statements

* `NeuralLoop.Plant.stays`: **from the first region, the state is in the region number `min t N` at
  every step `t`**, whatever the disturbances and errors within their bounds.
* `NeuralLoop.Plant.limits`: every limit holds at every step.

## Implementation notes

`F` is evaluated over the real numbers, with the true sine and the true products. When it stands for
a differential equation solved over a sampling period, it is a model, and what it leaves out must be
in `w`: `Englib.Control.NeuralLoop.Flow` proves the claim for the differential equation itself.

## Tags

neural network controller, nonlinear plant, closed loop, invariant set, reachability

## Summary

- Contents: a plant given by a formula (products, sines, exponentials, quotients) steered by a
  neural network, with bounded disturbances, command errors and measurement errors
- Results: with a chain of regions proved step by step, **the state stays in them at every step**

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

namespace Englib

namespace Control

namespace NeuralLoop

open Finset NeuralNet
open NeuralNet.GraphProof (sdotR_eq dotR node_push foldl_node at0_out)

lemma vec_eq {n : ℕ} {a : Array ℝ} {g : ℕ → ℝ} (h1 : a.size = n) (h2 : ∀ j < n, at0 a j = g j) :
    a = vec n g := by
  refine Array.ext (by rw [h1, vec_size]) fun j h3 h4 => ?_
  have hj : j < n := h1 ▸ h3
  have e1 := at0_eq a j
  have e2 := at0_eq (vec n g) j
  rw [dite_eq_left_of_eq_true (eq_true h3)] at e1
  rw [dite_eq_left_of_eq_true (eq_true h4)] at e2
  rw [← e1, ← e2, h2 j hj, at0_vec, ite_eq_left hj]

lemma vec_congr {n : ℕ} {f g : ℕ → ℝ} (h : ∀ j < n, f j = g j) : vec n f = vec n g :=
  vec_eq (vec_size n f) fun j hj => by rw [at0_vec, ite_eq_left hj, h j hj]

namespace Plant

lemma linear_eval (s : ℕ) (rows : List (List (ℕ × ℚ))) (vals : Array (Array ℝ)) :
    ((linear s rows).evalR vals).size = rows.length ∧ ∀ i,
      at0 ((linear s rows).evalR vals) i =
        ((rows.getD i []).map fun p => (p.2 : ℝ) * at0 (node vals s) p.1).sum := by
  refine ⟨by simp [linear, GOp.evalR], fun i => ?_⟩
  simp only [linear, GOp.evalR, at0_zipWith]
  by_cases hi : i < rows.length
  · simp [hi, sdotR_eq, List.getD_eq_getElem?_getD]
  · simp [hi, List.getD_eq_getElem?_getD]

section front

variable (L : Plant)

/-- **The input of the plant**: the state `x`, then the applied command `u`. -/
noncomputable def joint (x u : ℕ → ℝ) : Array ℝ :=
  vec (L.n + L.m) fun i => if i < L.n then x i else u (i - L.n)

/-- **The command**: the output of the network at the measured state `x + e`. -/
noncomputable def command (x e : ℕ → ℝ) : Array ℝ :=
  gEval L.net.toList (vec L.n fun i => x i + e i)

/-- **What the plant gives** for the state `x`, when the command of the state `x₀` measured with the
error `e` is applied with the error `v`. -/
noncomputable def out (x x₀ v e : ℕ → ℝ) : Array ℝ :=
  gEval L.f.toList (L.joint x fun j => at0 (L.command x₀ e) j + v j)

lemma rows_getD (r q : ℕ → List (ℕ × ℚ)) {i : ℕ} (hi : i < L.n + L.m) :
    (L.rows r q).getD i [] = if i < L.n then r i else q (i - L.n) := by
  simp [rows, List.getD_eq_getElem?_getD, hi]

lemma rows_length (r q : ℕ → List (ℕ × ℚ)) : (L.rows r q).length = L.n + L.m := by simp [rows]

lemma linear_rows (s : ℕ) (r q : ℕ → List (ℕ × ℚ)) (vals : Array (Array ℝ)) (g : ℕ → ℝ)
    (h1 : ∀ i < L.n, ((r i).map fun p => (p.2 : ℝ) * at0 (node vals s) p.1).sum = g i)
    (h2 : ∀ j < L.m, ((q j).map fun p => (p.2 : ℝ) * at0 (node vals s) p.1).sum = g (L.n + j)) :
    (linear s (L.rows r q)).evalR vals = vec (L.n + L.m) g := by
  obtain ⟨e1, e2⟩ := linear_eval s (L.rows r q) vals
  refine vec_eq (e1.trans (L.rows_length r q)) fun i hi => ?_
  rw [e2, L.rows_getD r q hi]
  split_ifs with h
  · exact h1 i h
  · rw [h2 (i - L.n) (by omega), show L.n + (i - L.n) = i by omega]

lemma zip_vec {n : ℕ} (f g : ℕ → ℝ) :
    Array.zipWith (· + ·) (vec n f) (vec n g) = vec n fun i => f i + g i := by
  refine vec_eq (by simp [vec_size]) fun j hj => ?_
  rw [at0_zipWith', ite_eq_left (by simp [vec_size, hj]), at0_vec, at0_vec, ite_eq_left hj,
    ite_eq_left hj]

variable {L} {I : Array ℝ} {z v e : ℕ → ℝ}

/-- **What the nodes of the front hold**: the controller sees the measured state, and the plant the
state and the applied command. -/
lemma front_spec (hz : ∀ j < L.n, at0 I j = z j) (hv : ∀ j < L.m, at0 I (L.n + j) = v j)
    (he : ∀ j < L.n, at0 I (L.n + L.m + j) = e j) :
    let R := L.front.foldl pushOp #[I]
    R.size = L.outputAt + 1 ∧ node R 0 = I ∧
      node R (L.net.size + 3) = L.joint (fun _ => 0) (at0 (L.command (ofZ L z) e)) ∧
      ∀ i ≤ L.f.size, node R (L.inputAt + i) = node (gRun L.f.toList
        (L.joint (ofZ L z) fun j => at0 (L.command (ofZ L z) e) j + v j)) i := by
  -- the measured state
  set y := vec L.n fun i => ofZ L z i + e i with hy
  set o₁ := linear 0 ((List.range L.n).map fun i =>
    rowOf 0 L.n (ent L.T i) ++ [(L.n + L.m + i, 1)]) with ho₁
  have tz : ∀ i, ((rowOf 0 L.n (ent L.T i)).map fun p => (p.2 : ℝ) * at0 I p.1).sum =
      ofZ L z i := fun i => by
    rw [sum_rowOf, ofZ]
    exact sum_congr rfl fun j hj => by rw [Nat.zero_add, hz j (mem_range.1 hj)]
  have hI : node #[I] 0 = I := by simp [node]
  have h1 : o₁.evalR #[I] = y := by
    obtain ⟨e1, e2⟩ := linear_eval 0 ((List.range L.n).map fun i =>
      rowOf 0 L.n (ent L.T i) ++ [(L.n + L.m + i, (1 : ℚ))]) #[I]
    refine vec_eq (e1.trans (by simp)) fun i hi => ?_
    rw [ho₁, e2, hI]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some, List.map_append, List.sum_append, tz, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Rat.cast_one, one_mul, add_zero, he i hi]
  -- the controller
  set A : Array (Array ℝ) := #[I, y] with hA
  set B := (place 1 2 L.net.toList).foldl pushOp A with hB
  have hAs : A.size = 2 := rfl
  obtain ⟨b1, b2⟩ := foldl_node (place 1 2 L.net.toList) A
  have hBs : B.size = L.net.size + 2 := by
    refine b1.trans ?_
    simp [place, hAs, Nat.add_comm]
  have hB0 : node B 0 = I := (b2 0 (by simp [hAs])).trans (by simp [hA, node])
  have hBu : node B (L.net.size + 1) = L.command (ofZ L z) e := by
    have := run_place (s := 1) L.net.toList (vals' := A) (x := y) (by simp [hAs])
      (by simp [hA, node]) L.net.size
    rw [hAs, ← hB] at this
    have hp : placed 1 2 L.net.size = L.net.size + 1 := by unfold placed; split_ifs <;> omega
    rw [hp] at this
    rw [this, command, gEval, Array.length_toList]
  -- the input of the plant
  set c₁ := L.joint (ofZ L z) v with hc₁
  set c₂ := L.joint (fun _ => 0) (at0 (L.command (ofZ L z) e)) with hc₂
  have k1 : (linear 0 (L.rows (fun i => rowOf 0 L.n (ent L.T i))
      fun j => [(L.n + j, 1)])).evalR B = c₁ := by
    refine L.linear_rows 0 _ _ B _ (fun i hi => ?_) fun j hj => ?_
    · rw [hB0, tz, ite_eq_left hi]
    · rw [hB0, ite_eq_right (by omega), Nat.add_sub_cancel_left]
      simp [hv j hj]
  have k2 : (linear (L.net.size + 1) (L.rows (fun _ => []) fun j => [(j, 1)])).evalR (B.push c₁) =
      c₂ := by
    have hn : node (B.push c₁) (L.net.size + 1) = L.command (ofZ L z) e := by
      rw [node_push, ite_eq_right (by omega), hBu]
    refine L.linear_rows _ _ _ _ _ (fun i hi => ?_) fun j hj => ?_
    · rw [ite_eq_left hi]; simp
    · rw [hn, ite_eq_right (by omega), Nat.add_sub_cancel_left]; simp
  set c₃ := L.joint (ofZ L z) fun j => at0 (L.command (ofZ L z) e) j + v j with hc₃
  have k3 : (GOp.add (L.net.size + 2) (L.net.size + 3)).evalR ((B.push c₁).push c₂) = c₃ := by
    have n1 : node ((B.push c₁).push c₂) (L.net.size + 2) = c₁ := by
      rw [node_push, ite_eq_right (by simp [hBs]), node_push, ite_eq_left hBs.symm]
    have n2 : node ((B.push c₁).push c₂) (L.net.size + 3) = c₂ := by
      rw [node_push, ite_eq_left (by simp [hBs])]
    rw [GOp.evalR, n1, n2, hc₁, hc₂, hc₃, joint, joint, joint, zip_vec]
    refine vec_congr fun j _ => ?_
    split_ifs <;> ring
  -- the plant
  set C := ((B.push c₁).push c₂).push c₃ with hC
  have hCs : C.size = L.inputAt + 1 := by simp [hC, hBs, inputAt]
  have hCi : node C L.inputAt = c₃ := by rw [hC, node_push, ite_eq_left (by simp [hBs, inputAt])]
  have hR : L.front.foldl pushOp #[I] =
      (place L.inputAt (L.inputAt + 1) L.f.toList).foldl pushOp C := by
    unfold front
    rw [← ho₁]
    simp only [List.foldl_cons, List.foldl_append, List.foldl_nil]
    have e0 : pushOp #[I] o₁ = A := by rw [pushOp, h1]; rfl
    rw [e0, ← hB]
    simp only [pushOp]
    rw [k1, k2, k3]
  obtain ⟨r1, r2⟩ := foldl_node (place L.inputAt (L.inputAt + 1) L.f.toList) C
  simp only [hR]
  refine ⟨?_, ?_, ?_, fun i _ => ?_⟩
  · refine r1.trans ?_
    simp [hCs, place, outputAt]; omega
  · refine (r2 0 (by omega)).trans ?_
    rw [hC, node_push, ite_eq_right (by simp), node_push, ite_eq_right (by simp), node_push,
      ite_eq_right (by omega), hB0]
  · refine (r2 _ (by rw [hCs, inputAt]; omega)).trans ?_
    rw [hC, node_push, ite_eq_right (by simp [hBs]), node_push, ite_eq_left (by simp [hBs])]
  · have := run_place (s := L.inputAt) L.f.toList (vals' := C) (by omega) hCi i
    rw [hCs] at this
    have hp : placed L.inputAt (L.inputAt + 1) i = L.inputAt + i := by
      unfold placed; split_ifs <;> omega
    rwa [hp] at this

lemma out_node (x x₀ v e : ℕ → ℝ) : L.out x x₀ v e = node (gRun L.f.toList
    (L.joint x fun j => at0 (L.command x₀ e) j + v j)) L.f.size := by
  rw [out, gEval, Array.length_toList]

/-- **The graph computes a step of the loop**, but for the disturbance: entry `i` of its output is
entry `i` of `T⁻¹ F`. -/
theorem gEval_ops (hz : ∀ j < L.n, at0 I j = z j) (hv : ∀ j < L.m, at0 I (L.n + j) = v j)
    (he : ∀ j < L.n, at0 I (L.n + L.m + j) = e j) {i : ℕ} (hi : i < L.n) :
    at0 (gEval L.ops I) i =
      ∑ k ∈ range L.n, (ent L.Ti i k : ℝ) * at0 (L.out (ofZ L z) (ofZ L z) v e) k := by
  obtain ⟨h1, -, -, h2⟩ := front_spec hz hv he
  have hl := (foldl_node L.front #[I]).1
  have hlen : L.ops.length = (L.front.foldl pushOp #[I]).size := by
    refine Eq.trans ?_ hl.symm
    simp [ops, Nat.add_comm]
  have := h2 L.f.size le_rfl
  rw [gEval, gRun, ops, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ops, hlen,
    node_push, ite_eq_left rfl, (linear_eval _ _ _).2]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
    Option.getD_some, sum_rowOf, out_node, ← this]
  exact sum_congr rfl fun k _ => by rw [Nat.zero_add]; rfl

end front

/-! ### A step -/

/-- **`x'` may be the state after `x`**: for some disturbance `w`, some error `v` of the command and
some error `e` of the measure, within their bounds, `x' = F(x, net(x + e) + v) + w`. -/
def Next (L : Plant) (x x' : Array ℝ) : Prop :=
  x'.size = L.n ∧ ∃ w v e : ℕ → ℝ, (∀ i < L.n, |w i| ≤ at0 L.W i) ∧ (∀ j < L.m, |v j| ≤ at0 L.V j) ∧
    (∀ i < L.n, |e i| ≤ at0 L.E i) ∧
      ∀ i < L.n, at0 x' i = at0 (L.out (at0 x) (at0 x) v e) i + w i

variable {L : Plant}

/-- A disturbance moves a coordinate by at most `push`. -/
lemma abs_push {w : ℕ → ℝ} (hw : ∀ i < L.n, |w i| ≤ at0 L.W i) (i : ℕ) :
    |∑ k ∈ range L.n, (ent L.Ti i k : ℝ) * w k| ≤ L.push i := by
  rw [push, rsum_cast]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  rw [abs_mul]
  have : ((if 0 ≤ ent L.Ti i k then ent L.Ti i k else -ent L.Ti i k : ℚ) : ℝ) =
      |(ent L.Ti i k : ℝ)| := by
    split_ifs with h
    · rw [abs_of_nonneg (by exact_mod_cast h)]
    · rw [abs_of_neg (by exact_mod_cast not_le.1 h)]; push_cast; rfl
  push_cast at this ⊢
  rw [this]
  exact mul_le_mul_of_nonneg_left (hw k (mem_range.1 hk)) (abs_nonneg _)

/-- What the plant gives depends on the first entries of the state only. -/
lemma out_congr {x x' x₀ x₀' : ℕ → ℝ} (h : ∀ i < L.n, x i = x' i) (h₀ : ∀ i < L.n, x₀ i = x₀' i)
    (v e : ℕ → ℝ) : L.out x x₀ v e = L.out x' x₀' v e := by
  have h1 : L.command x₀ e = L.command x₀' e := by
    unfold command
    rw [vec_congr fun j hj => by rw [h₀ j hj]]
  unfold out joint
  rw [h1, vec_congr fun j _ => ?_]
  split_ifs with hj
  · exact h j hj
  · rfl

/-- The inputs of the front. -/
noncomputable def input (L : Plant) (z v e : ℕ → ℝ) : Array ℝ :=
  vec L.n z ++ vec L.m v ++ vec L.n e

section entries

variable (L) (z v e : ℕ → ℝ)

lemma input_size : (L.input z v e).size = L.n + L.m + L.n := by
  simp [input, vec_size, Nat.add_assoc]

lemma input_z {j : ℕ} (h : j < L.n) : at0 (L.input z v e) j = z j := by
  simp only [input, at0_append, Array.size_append, vec_size]
  rw [ite_eq_left (by omega), ite_eq_left h, at0_vec, ite_eq_left h]

lemma input_v {j : ℕ} (h : j < L.m) : at0 (L.input z v e) (L.n + j) = v j := by
  simp only [input, at0_append, Array.size_append, vec_size]
  rw [ite_eq_left (by omega), ite_eq_right (by omega), at0_vec, Nat.add_sub_cancel_left,
    ite_eq_left h]

lemma input_e {j : ℕ} (h : j < L.n) : at0 (L.input z v e) (L.n + L.m + j) = e j := by
  simp only [input, at0_append, Array.size_append, vec_size]
  rw [ite_eq_right (by omega), at0_vec, Nat.add_sub_cancel_left, ite_eq_left h]

end entries

lemma input_box {S : Region} {z v e : ℕ → ℝ}
    (hz : ∀ j < L.n, ((at0 S.1 j : ℚ) : ℝ) ≤ z j ∧ z j ≤ (at0 S.2 j : ℚ))
    (hv : ∀ j < L.m, |v j| ≤ at0 L.V j) (he : ∀ i < L.n, |e i| ≤ at0 L.E i) :
    BoxA (L.low S) (L.high S) (L.input z v e) := by
  refine boxA_append (boxA_append (boxA_vec hz) ?_) ?_
  · exact boxA_vec fun j hj => by have := abs_le.1 (hv j hj); push_cast; exact this
  · exact boxA_vec fun j hj => by have := abs_le.1 (he j hj); push_cast; exact this

/-- **A passing proof takes the states of a region into the next one**, whatever the disturbance and
the errors within their bounds. -/
theorem step_mem (hT : inverseOk L = true) {S S' : Region} {t : GraphProof.Tree}
    (h : GraphFast.check (L.query S S') t = true) {x x' : Array ℝ} (hx : In L S x)
    (hn : L.Next x x') : In L S' x' := by
  obtain ⟨hxs, z, hz, hxz⟩ := hx
  obtain ⟨hxs', w, v, e, hw, hv, he, hstep⟩ := hn
  have hxz' : ∀ i < L.n, at0 x i = ofZ L z i := hxz
  have hc := GraphFast.sound_all h rfl (input_box hz hv he)
  refine ⟨hxs', fun i => ∑ k ∈ range L.n, (ent L.Ti i k : ℝ) * at0 x' k, fun i hi => ?_,
    fun i hi => (ofZ_inverse hT _ hi).symm⟩
  have h1 := within_spec hc hi
  have e1 : (L.query S S').ops.toList = L.ops := rfl
  rw [e1, gEval_ops (fun j hj => L.input_z z v e hj) (fun j hj => L.input_v z v e hj)
    (fun j hj => L.input_e z v e hj) hi] at h1
  have h2 := abs_le.1 (abs_push hw i)
  have h3 : ∑ k ∈ range L.n, (ent L.Ti i k : ℝ) * at0 x' k =
      ∑ k ∈ range L.n, (ent L.Ti i k : ℝ) * at0 (L.out (ofZ L z) (ofZ L z) v e) k +
        ∑ k ∈ range L.n, (ent L.Ti i k : ℝ) * w k := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    rw [hstep k (mem_range.1 hk), out_congr hxz' hxz']; ring
  simp only [h3]
  push_cast at h1
  exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

/-! ### Every step -/

variable {Ss : List Region} {ls : List (Array ℚ × ℚ)} {ts : List GraphProof.Tree}

/-- **From the first region, the state is in the region of each step, for ever**: `x t` is any
motion of the loop, whatever the disturbance and the errors at each step, within their bounds. -/
theorem stays (h : L.check Ss ls ts = true) {x : ℕ → Array ℝ} (h0 : In L (region Ss 0) (x 0))
    (hx : ∀ t, L.Next (x t) (x (t + 1))) (t : ℕ) : In L (region Ss t) (x t) := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hT, hne⟩, hlen⟩, hall⟩, -⟩ := h
  induction t with
  | zero => exact h0
  | succ t ih =>
    obtain ⟨tr, this⟩ :=
      chain (ok := fun p t => GraphFast.check (L.query p.1 p.2) t) hne hlen hall t
    exact step_mem hT this ih (hx t)

/-- **Every limit holds at every step.** -/
theorem limits (h : L.check Ss ls ts = true) {x : ℕ → Array ℝ} (h0 : In L (region Ss 0) (x 0))
    (hx : ∀ t, L.Next (x t) (x (t + 1))) (t : ℕ) :
    ∀ l ∈ ls, ∑ i ∈ range L.n, ((at0 l.1 i : ℚ) : ℝ) * at0 (x t) i ≤ l.2 := by
  intro l hl
  have hin := stays h h0 hx t
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, beq_iff_eq,
    List.all_eq_true] at h
  exact limit_mem (h.2 _ (region_mem h.1.1.1.2 t) l hl) hin

end Plant

end NeuralLoop

end Control

end Englib
