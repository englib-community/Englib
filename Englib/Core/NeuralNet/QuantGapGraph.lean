/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.GraphFast
public import Englib.Core.NeuralNet.IntGraph
public import Englib.Core.NeuralNet.QuantGapGraph.Defs

/-!
# The gap between an integer network graph and its original

An 8-bit integer network with convolutions (`IntGraph`) is made from a network with real weights.
This module bounds how far the outputs of the two may be at the same real input, for every input of
a box: the quantisation of the input, the rounding of each requantisation, the saturation of each
clamp, the poolings and the additions with different scales are all included.

**The method.** Both networks go side by side into one graph over the real numbers. The integer
nodes are there as the real numbers that they stand for, `s (v − z)`: a requantisation is then an
affine map with an error that its law bounds (`Requant.Law.near`), and a clamp is a sum of ReLUs.
Each integer node is the twin of the node of the original that it stands for, so that the check of
`Englib.Core.NeuralNet.GraphFast` bounds the difference of the two by linear forms, from node to
node, and not each network alone.

**The plan of the joint graph is not trusted.** Each of its nodes has a stated meaning (`Link`), and
`Env.make` gives a node only when its operation computes this meaning from the nodes before it. How
a plan is found (`Plan.find`) needs no proof.

**The input.** The integer input is `clamp(qlo, qhi, m)`, for any integer `m` within `e` steps of
`z + x / s` (`Quantised`). With `e = 1/2` this is a rounding to nearest of the exact quotient, with
ties in any direction; a runtime that divides in floating point needs a little more.

## Main definitions

* `QuantGapGraph.Query`, `QuantGapGraph.check`: the two networks with a box, and the check.
* `QuantGapGraph.Quantised`: which integers are the quantised input.

## Main statements

* `QuantGapGraph.make_near`: **every node of the joint graph means what it says**.
* `QuantGapGraph.sound`: **if the check passes, the outputs of the two networks meet every claim at
  every real input of the box**; `QuantGapGraph.near`: **they are within the gaps claimed**.
* `QuantGapGraph.lt_of_gap`, `QuantGapGraph.lt_of_margin`: **where the original prefers a class by
  more than the gap, the integer network prefers it too**.
* `QuantGapGraph.check_fits`: no 32-bit number of the integer network overflows.

## Implementation notes

The error of an affine map of the joint graph is written in its bias, after the entries of the rows,
which its value does not read (`errsOf`). The bounds take each rounding at its worst, all at the
same time: the gap found by trying inputs is smaller.

## References

* B. Jacob et al., "Quantization and Training of Neural Networks for Efficient
  Integer-Arithmetic-Only Inference", CVPR 2018, <https://arxiv.org/abs/1712.05877>
* B. Paulsen, J. Wang, C. Wang, "ReluDiff: Differential Verification of Deep Neural Networks",
  ICSE 2020, <https://arxiv.org/abs/2001.03662>

## Tags

neural network, quantisation, int8, convolution, reference network, forward error, equivalence

## Summary

- Contents: the gap between an 8-bit integer network with convolutions and its original with real
  weights, with the input quantisation, requantisation, saturation and additions included
- Results: **the outputs of both are within the claimed gaps at every real input of a box**; the
  same class where the margin of the original is greater than the gap
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace QuantGapGraph

open GraphProof (Arith gridBits up ofGrid exactA Run HasErr dotR rowL)
open IntGraph (IOp val)
open Requant (Law)

/-! ### Affine maps with an error -/

/-- **The vector `w` is the output of an operation, within the bounds on its errors** (`errsOf`),
with the vectors `V` of the nodes before it. -/
def Near (op : GOp) (V : Array (Array ℝ)) (w : Array ℝ) : Prop :=
  w.size = (op.evalR V).size ∧
    ∀ j, |at0 w j - at0 (op.evalR V) j| ≤ |((at0 (errsOf op) j : ℚ) : ℝ)|

lemma ext_at0 {a b : Array ℝ} (h : a.size = b.size) (h' : ∀ j, at0 a j = at0 b j) : a = b := by
  refine Array.ext h fun i h1 h2 => ?_
  have := h' i
  simpa [at0_eq, h1, h2] using this

/-- An operation without bounds on its errors is exact. -/
lemma Near.eq {op : GOp} {V : Array (Array ℝ)} {w : Array ℝ} (h : Near op V w)
    (he : errsOf op = #[]) : w = op.evalR V := by
  refine ext_at0 h.1 fun j => ?_
  have := h.2 j
  rw [he] at this
  rw [show at0 (#[] : Array ℚ) j = 0 by simp [at0], Rat.cast_zero, abs_zero] at this
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

lemma le_ofGrid_up (q : ℚ) : (|q| : ℝ) ≤ (ofGrid (up gridBits (Float.qabs q)) : ℚ) := by
  rw [GraphProof.ofGrid_cast, le_div_iff₀ (GraphProof.two_pow_pos _)]
  have := GraphProof.le_up gridBits (Float.qabs q)
  rw [Float.qabs_eq, Rat.cast_abs] at this
  rwa [Float.qabs_eq]

lemma at0_errs (op : GOp) (j : ℕ) :
    |((at0 (errsOf op) j : ℚ) : ℝ)| ≤
      (ofGrid (at0 ((errsOf op).map fun e => up gridBits (Float.qabs e)) j) : ℚ) := by
  rw [at0_map]
  split_ifs with h
  · exact le_ofGrid_up _
  · rw [at0_eq, dite_eq_right_of_eq_false (eq_false h)]
    simp [ofGrid]

/-- **The values of the nodes are a run** for the arithmetic of the joint graph, if each is the
output of its operation within the bounds on its errors. -/
theorem run_of_near {ops : Array GOp} (hw : GraphProof.wellFormed ops = true)
    {V : Array (Array ℝ)}
    (h : ∀ i < ops.size, Near (ops.getD i default) V (node V (i + 1))) : Run gapA ops V := by
  simp only [GraphProof.wellFormed, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hw
  have hsm : ∀ op : GOp, GraphProof.isSmooth op = true → errsOf op = #[] := by
    intro op; cases op <;> simp [GraphProof.isSmooth, errsOf]
  have hsoft : ∀ op : GOp, GraphProof.isSoft op = true → errsOf op = #[] := by
    intro op; cases op <;> simp [GraphProof.isSoft, errsOf]
  refine ⟨hw, fun i hi bs hB r hr => ?_, fun i hi s hs j hj l u h1 h2 r hr => ?_,
    fun _ i hi hs => (h i hi).eq (hsoft _ hs), fun i hi _ => (h i hi).1⟩
  · obtain ⟨n1, n2⟩ := h i hi
    generalize ops.getD i default = op at *
    simp only [gapA] at hr
    cases he : exactA.step (GraphProof.intRows op) bs op with
    | none => simp [he] at hr
    | some q =>
      obtain ⟨⟨b1, b2, b3⟩, hq⟩ := GraphProof.exactA_mem op hB he
      simp only [he] at hr
      split_ifs at hr with hE
      · obtain rfl := Option.some.inj hr
        have h0 : errsOf op = #[] := by simpa using hE
        have := Near.eq ⟨n1, n2⟩ h0
        rw [this]
        refine ⟨⟨b1, b2, b3⟩, fun _ j => ?_⟩
        rw [hq, sub_self, abs_zero, GraphProof.ofGrid_cast]
        simp [at0]
      · obtain rfl := Option.some.inj hr
        have key : ∀ j, |at0 (node V (i + 1)) j - at0 (op.evalR V) j| ≤
            (ofGrid (at0 ((errsOf op).map fun e => up gridBits (Float.qabs e)) j) : ℚ) :=
          fun j => (n2 j).trans (at0_errs op j)
        refine ⟨⟨by simp [b1, n1], by simp [b2, n1], fun j => ?_⟩, fun _ => key⟩
        have k := abs_le.1 (key j)
        have b := b3 j
        by_cases hj : j < (node V (i + 1)).size
        · generalize (errsOf op).map (fun e => up gridBits (Float.qabs e)) = E at k ⊢
          have e1 : at0 (q.1.1.mapIdx fun j l => l - ofGrid (at0 E j)) j =
              at0 q.1.1 j - ofGrid (at0 E j) := by
            simp [at0_eq q.1.1, at0_eq (Array.mapIdx _ _), b1, ← n1, hj]
          have e2 : at0 (q.1.2.mapIdx fun j u => u + ofGrid (at0 E j)) j =
              at0 q.1.2 j + ofGrid (at0 E j) := by
            simp [at0_eq q.1.2, at0_eq (Array.mapIdx _ _), b2, ← n1, hj]
          rw [e1, e2]
          push_cast
          constructor <;> linarith [k.1, k.2, b.1, b.2]
        · have z1 : at0 (node V (i + 1)) j = 0 := GraphProof.at0_out (by omega)
          rw [z1, GraphProof.at0_out (by simp [b1, ← n1]; omega),
            GraphProof.at0_out (by simp [b2, ← n1]; omega)]
          simp
  · have e : errsOf (ops.getD i default) = #[] := by
      revert hs; generalize ops.getD i default = op
      cases op <;> simp [GraphProof.lineSrc, errsOf]
    rw [(h i hi).eq e]
    generalize ops.getD i default = op at hs hr ⊢
    cases op <;> simp only [GraphProof.lineSrc, reduceCtorEq, Option.some.injEq] at hs <;>
      subst hs <;> simp only [GOp.evalR] <;> rw [at0_map, ite_eq_left hj]
    · obtain rfl := Option.some.inj hr; exact SmoothLine.sigLines_mem h1 h2
    · obtain rfl := Option.some.inj hr; exact SmoothLine.tanhLines_mem h1 h2
    · obtain rfl := Option.some.inj hr; exact SmoothLine.expLines_mem h1 h2
    · exact SmoothLine.recipLines_mem hr h1 h2
    · obtain rfl := Option.some.inj hr; exact SmoothLine.sinLines_mem h1 h2
    · obtain rfl := Option.some.inj hr; exact SmoothLine.cosLines_mem h1 h2

/-! ### What the nodes mean -/

/-- The real vector that a node stands for (`Link`), from the vectors `refs` of the nodes of the
original network and those `vs` of the nodes of the integer one. -/
noncomputable def Link.value (E : Env) (refs : Array (Array ℝ)) (vs : Array (Array ℤ)) :
    Link → Array ℝ
  | .ref i => node refs i
  | .zero n => Array.replicate n 0
  | .int i s z => (val vs i).map fun v : ℤ => (s : ℝ) * ((v : ℝ) - z)
  | .up i s c a b => (val vs i).map fun v : ℤ => (a : ℝ) * max 0 ((s : ℝ) * ((v : ℝ) - c)) + b
  | .low i h s z => (val vs i).map fun v : ℤ => (s : ℝ) * (min (h : ℝ) (v : ℝ) - z)
  | .out s z l r => ((val vs E.iops.size).map fun v : ℤ =>
      if l then (s : ℝ) * ((v : ℝ) - z) else 0) ++
      (node refs E.ref.size).map fun y => if r then y else 0

/-- **What is true of a run of the two networks** at the same input, as far as `Env.make` needs
it. -/
structure Holds (E : Env) (refs : Array (Array ℝ)) (vs : Array (Array ℤ)) : Prop where
  /-- Each node of the original is the output of its operation. -/
  next : ∀ i < E.ref.size, node refs (i + 1) = (E.ref.getD i default).evalR refs
  /-- The numbers of entries are right. -/
  size : ∀ i, (node refs i).size = E.sizes.getD i 0
  /-- Each node of the integer network is the output of its operation. -/
  good : IntGraph.Good E.iops vs
  /-- The nodes of the integer network are in their boxes. -/
  inv : IntGraph.Inv E.bs vs
  /-- The integer input has as many entries as the real one. -/
  insize : (val vs 0).size = (node refs 0).size
  /-- It is the quantised input, within its error. -/
  input : ∀ j < (node refs 0).size,
    |((at0 (val vs 0) j : ℤ) : ℝ) - E.z - at0 (node refs 0) j / E.s| ≤ E.e

variable {E : Env} {refs : Array (Array ℝ)} {vs : Array (Array ℤ)}

lemma Holds.isize (H : Holds E refs vs) (i : ℕ) : E.isize i = (val vs i).size := (H.inv i).1

lemma iop_getD {k : ℕ} {o : IOp} (h : E.iops[k]? = some o) :
    k < E.iops.size ∧ E.iops.getD k default = o := by
  obtain ⟨h1, h2⟩ := Array.getElem?_eq_some_iff.1 h
  exact ⟨h1, by rw [IntGraph.getD_mem h1, h2]⟩

lemma Holds.nextI (H : Holds E refs vs) {k : ℕ} {o : IOp} (h : E.iops[k]? = some o) :
    val vs (k + 1) = o.eval vs ∧ o.Ok vs := by
  obtain ⟨h1, h2⟩ := iop_getD h
  have a := H.good.next k h1
  have b := H.good.ok k h1
  rw [h2] at a b
  exact ⟨a, b⟩

lemma at0_all {x : Array ℤ} {P : ℤ → Bool} (h : x.all P = true) {j : ℕ} (hj : j < x.size) :
    P (at0 x j) = true := by
  rw [at0_eq, dite_eq_left_of_eq_true (eq_true hj)]
  exact Array.all_eq_true_iff_forall_mem.1 h _ (Array.getElem_mem hj)

/-- A clamp that cuts nothing changes nothing. -/
lemma Holds.same (H : Holds E refs vs) {i' i : ℕ} (h : E.same i' i = true) :
    val vs i = val vs i' := by
  unfold Env.same at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [beq_iff_eq.1 h]
  cases i with
  | zero => simp at h
  | succ k =>
    dsimp only at h
    split at h
    · rename_i src lo hi hk
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, h1⟩, h2⟩ := h
      rw [(H.nextI hk).1, IOp.eval]
      obtain ⟨b1, b2, b3⟩ := H.inv src
      refine Array.ext (by simp) fun j hj hj' => ?_
      have a1 := at0_all h1 (j := j) (by omega)
      have a2 := at0_all h2 (j := j) (by omega)
      have a3 := b3 j
      simp only [decide_eq_true_eq] at a1 a2
      simp only [Array.getElem_map, IntGraph.clampI]
      have e : (val vs src)[j] = at0 (val vs src) j := by simp [at0_eq, hj']
      rw [e]
      omega
    · simp at h

/-! ### The operations of the joint graph -/

lemma affine_near {V : Array (Array ℝ)} {p : ℕ} {R : Array (Array (ℕ × ℚ))} {B F : Array ℚ}
    (hs : B.size = R.size) {w : Array ℝ} (hw : w.size = R.size)
    (h : ∀ j < R.size, |at0 w j - ((at0 B j : ℚ) + sdotR (R.getD j #[]) (node V p))| ≤
      |((at0 F j : ℚ) : ℝ)|) : Near (.affine p R (B ++ F)) V w := by
  have he : errsOf (.affine p R (B ++ F)) = F := by
    simp only [errsOf, ← hs]
    simp
  rw [Near, he]
  refine ⟨by simp [GOp.evalR, hw, hs], fun j => ?_⟩
  simp only [GOp.evalR]
  by_cases hj : j < R.size
  · have hB : j < B.size := by omega
    have := h j hj
    rw [at0_zipWith, dite_eq_left_of_eq_true (eq_true ⟨hj, by rw [Array.size_append]; omega⟩)]
    rw [at0_eq B, dite_eq_left_of_eq_true (eq_true hB), Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem hj] at this
    simpa [Array.getElem_append, hB] using this
  · rw [GraphProof.at0_out (by omega), GraphProof.at0_out (by simp [hs]; omega)]
    simp

lemma affine_exact {V : Array (Array ℝ)} {p : ℕ} {R : Array (Array (ℕ × ℚ))} {B : Array ℚ}
    (hs : B.size = R.size) {w : Array ℝ} (hw : w.size = R.size)
    (h : ∀ j < R.size, at0 w j = (at0 B j : ℚ) + sdotR (R.getD j #[]) (node V p)) :
    Near (.affine p R B) V w := by
  have := affine_near (V := V) (p := p) (F := #[]) hs hw fun j hj => by
    rw [h j hj, sub_self, abs_zero]; positivity
  simpa using this

lemma near_of_eq {op : GOp} {V : Array (Array ℝ)} {w : Array ℝ} (h : w = op.evalR V) :
    Near op V w := by
  subst h
  exact ⟨rfl, fun j => by rw [sub_self, abs_zero]; positivity⟩

lemma sdotR_one (j : ℕ) (a : ℚ) (x : Array ℝ) : sdotR #[(j, a)] x = a * at0 x j := by
  simp [sdotR]

lemma sdotR_none (x : Array ℝ) : sdotR #[] x = 0 := by simp [sdotR]

lemma getD_idRows {n j : ℕ} (a : ℚ) (hj : j < n) : (idRows n a).getD j #[] = #[(j, a)] := by
  simp [idRows, Array.getD_eq_getD_getElem?, hj]

lemma at0_replicate (n j : ℕ) (a : ℚ) : at0 (Array.replicate n a) j = if j < n then a else 0 := by
  rw [at0_eq]; simp

/-- A multiple of the entries of a node, plus a constant. -/
lemma diag_near {V : Array (Array ℝ)} {p n : ℕ} {a b : ℚ} {w : Array ℝ} (hw : w.size = n)
    (h : ∀ j < n, at0 w j = a * at0 (node V p) j + b) :
    Near (.affine p (idRows n a) (Array.replicate n b)) V w := by
  refine affine_exact (by simp [idRows]) (by simp [idRows, hw]) fun j hj => ?_
  have hj : j < n := by simpa [idRows] using hj
  rw [getD_idRows a hj, sdotR_one, at0_replicate, ite_eq_left hj, h j hj]
  ring

lemma fromNodes_eval {V : Array (Array ℝ)} {p q : ℕ} (o : GOp)
    (h1 : node V p = node refs ((reads o).getD 0 0))
    (h2 : node V q = node refs ((reads o).getD 1 ((reads o).getD 0 0))) :
    (fromNodes p q o).evalR V = o.evalR refs := by
  cases o <;> simp only [reads, List.getD_cons_zero, List.getD_cons_succ] at h1 h2 <;>
    simp only [fromNodes, GOp.evalR, h1, h2]

lemma sum_scaled (g s' z' : ℝ) (x : Array ℝ) (v : Array ℤ) :
    ∀ row : List (ℕ × ℤ), (∀ q ∈ row, at0 x q.1 = s' * (at0 v q.1 - z')) →
    (row.map fun q => (g * q.2) * at0 x q.1).sum =
      g * s' * (((IntGraph.listSum 0 v row : ℤ) : ℝ) - z' * ((row.map (·.2)).sum : ℤ))
  | [], _ => by simp [IntGraph.listSum]
  | q :: row, h => by
    have ih := sum_scaled g s' z' x v row fun r hr => h r (by simp [hr])
    simp only [IntGraph.listSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, h q (by simp)]
    push_cast
    ring

lemma listSum_shift (zl : ℤ) (v : Array ℤ) : ∀ row : List (ℕ × ℤ),
    IntGraph.listSum zl v row = IntGraph.listSum 0 v row - zl * (row.map (·.2)).sum
  | [] => by simp [IntGraph.listSum]
  | q :: row => by
    have ih := listSum_shift zl v row
    simp only [IntGraph.listSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; ring

lemma rowTotal_eq (row : Array (ℕ × ℤ)) : rowTotal row = (row.toList.map (·.2)).sum := by
  unfold rowTotal
  rw [← Array.foldl_toList, IntGraph.foldl_add_eq, zero_add]

/-- **What `through` gives**: `σ_j v_j + τ_j`, for the vector `v` of the integer node. -/
lemma through_spec (H : Holds E refs vs) {V : Array (Array ℝ)} {links : Array Link}
    (hV : ∀ (p : ℕ) (L : Link), links[p]? = some L → node V p = L.value E refs vs) {p i : ℕ}
    {σ τ : ℕ → ℚ} {r : Array (Array (ℕ × ℚ)) × Array ℚ}
    (h : through E links p i σ τ = some r) :
    r.1.size = (val vs i).size ∧ r.2.size = r.1.size ∧ ∀ j < r.1.size,
      ((at0 r.2 j : ℚ) : ℝ) + sdotR (r.1.getD j #[]) (node V p) =
        σ j * ((at0 (val vs i) j : ℤ) : ℝ) + τ j := by
  unfold through at h
  split at h
  · rename_i i' s' z' hl
    have hp := hV p _ hl
    split_ifs at h with h0 hs
    · obtain rfl := Option.some.inj h
      have hn := H.isize i
      refine ⟨by simp [hn], by simp, fun j hj => ?_⟩
      have hj : j < E.isize i := by simpa using hj
      have hj' : j < (val vs i').size := by rw [← H.same hs, ← hn]; exact hj
      have h0' : (s' : ℝ) ≠ 0 := by exact_mod_cast h0
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, hj,
        ite_true, Option.map_some, Option.getD_some]
      rw [sdotR_one, at0_rangeMap, ite_eq_left hj, hp, Link.value, at0_map, ite_eq_left hj',
        H.same hs]
      push_cast
      field_simp
      ring
    · cases i with
      | zero => simp at h
      | succ k =>
        dsimp only at h
        split at h
        · rename_i src zl rows b bits hk
          split_ifs at h with hc
          obtain ⟨c1, c2⟩ := hc
          obtain rfl := Option.some.inj h
          have hsize : (val vs (k + 1)).size = rows.size := by
            rw [(H.nextI hk).1]; simp [IOp.eval, c2]
          refine ⟨by simp [hsize], by simp, fun j hj => ?_⟩
          have hj : j < rows.size := by simpa using hj
          have h0' : (s' : ℝ) ≠ 0 := by exact_mod_cast h0
          have hix : ∀ q ∈ rows[j].toList, at0 (node V p) q.1 =
              (s' : ℝ) * (at0 (val vs src) q.1 - z') := fun q hq => by
            obtain ⟨k1, k2⟩ := iop_getD hk
            have := H.good.index k k1 _ _ _ _ _ k2 rows[j] (Array.getElem_mem hj) q
              (by simpa using hq)
            rw [hp, Link.value, ← H.same c1, at0_map, ite_eq_left this]
          have hv : at0 (val vs (k + 1)) j = at0 b j + IntGraph.listSum zl (val vs src)
              rows[j].toList := by
            rw [(H.nextI hk).1, IOp.eval, at0_zipWith,
              dite_eq_left_of_eq_true (eq_true ⟨hj, by omega⟩), at0_eq b,
              dite_eq_left_of_eq_true (eq_true (show j < b.size by omega)), ← IntGraph.rowSum_eq]
          have e1 : ∀ f : ℕ → Array (ℕ × ℤ) → Array (ℕ × ℚ),
              (rows.mapIdx f).getD j #[] = f j rows[j] := fun f => by
            simp [Array.getD_eq_getD_getElem?, hj]
          have e2 : ∀ f : ℕ → Array (ℕ × ℤ) → ℚ, at0 (rows.mapIdx f) j = f j rows[j] := fun f => by
            simp [at0_eq, hj]
          dsimp only
          rw [e1, e2, GraphProof.sdotR_eq, hv, listSum_shift, rowTotal_eq]
          have := sum_scaled ((σ j : ℝ) / s') s' z' (node V p) (val vs src) rows[j].toList hix
          simp only [Array.toList_map, List.map_map, Function.comp_def] at this ⊢
          generalize (rows[j].toList.map fun q => q.2).sum = T at *
          push_cast at this ⊢
          rw [this]
          field_simp
          ring
        · simp at h
  · simp at h

/-! ### The parts of a clamp -/

section Clamp

variable {s : ℚ} {lo hi : ℤ}

lemma clampI_cast (lo hi v : ℤ) :
    ((IntGraph.clampI lo hi v : ℤ) : ℝ) = max (lo : ℝ) (min (hi : ℝ) (v : ℝ)) := by
  simp [IntGraph.clampI]

lemma mul_max' (h : 0 ≤ s) (a : ℝ) : max 0 ((s : ℝ) * a) = s * max 0 a := by
  have h' : (0 : ℝ) ≤ s := by exact_mod_cast h
  rw [mul_max_of_nonneg _ _ h', mul_zero]

lemma clamp_two (h : 0 ≤ s) (hc : lo ≤ hi) (v : ℤ) :
    (s : ℝ) * (((IntGraph.clampI lo hi v : ℤ) : ℝ) - ((lo : ℚ) : ℝ)) =
      ((1 : ℚ) : ℝ) * max 0 ((s : ℝ) * ((v : ℝ) - ((lo : ℚ) : ℝ))) + ((0 : ℚ) : ℝ) +
        (((-1 : ℚ) : ℝ) * max 0 ((s : ℝ) * ((v : ℝ) - ((hi : ℚ) : ℝ))) + ((0 : ℚ) : ℝ)) := by
  have hc' : (lo : ℝ) ≤ hi := by exact_mod_cast hc
  rw [mul_max' h, mul_max' h, clampI_cast]
  push_cast
  have : max (lo : ℝ) (min (hi : ℝ) v) - lo = max 0 ((v : ℝ) - lo) - max 0 ((v : ℝ) - hi) := by
    rcases le_total (v : ℝ) lo with h1 | h1 <;> rcases le_total (v : ℝ) hi with h2 | h2 <;>
      simp only [max_def, min_def] <;> split_ifs <;> linarith
  rw [this]; ring

lemma clamp_low (h : 0 ≤ s) (c z : ℚ) (v : ℤ) :
    (s : ℝ) * (min (c : ℝ) (v : ℝ) - z) = (s : ℝ) * ((v : ℝ) - z) +
      (((-1 : ℚ) : ℝ) * max 0 ((s : ℝ) * ((v : ℝ) - c)) + ((0 : ℚ) : ℝ)) := by
  rw [mul_max' h]
  push_cast
  have : min (c : ℝ) (v : ℝ) = v - max 0 ((v : ℝ) - c) := by
    rcases le_total (v : ℝ) c with h1 | h1 <;>
      simp only [max_def, min_def] <;> split_ifs <;> linarith
  rw [this]; ring

lemma clamp_high (h : 0 ≤ s) (hc : lo ≤ hi) (z : ℚ) (v : ℤ) :
    (s : ℝ) * (((IntGraph.clampI lo hi v : ℤ) : ℝ) - z) =
      (s : ℝ) * (min ((hi : ℚ) : ℝ) (v : ℝ) - z) +
      (((1 : ℚ) : ℝ) * max 0 (((-s : ℚ) : ℝ) * ((v : ℝ) - ((lo : ℚ) : ℝ))) + ((0 : ℚ) : ℝ)) := by
  have hc' : (lo : ℝ) ≤ hi := by exact_mod_cast hc
  rw [show ((-s : ℚ) : ℝ) * ((v : ℝ) - ((lo : ℚ) : ℝ)) = s * ((lo : ℝ) - v) by push_cast; ring,
    mul_max' h, clampI_cast]
  push_cast
  have : max (lo : ℝ) (min (hi : ℝ) v) = min (hi : ℝ) v + max 0 ((lo : ℝ) - v) := by
    rcases le_total (v : ℝ) lo with h1 | h1 <;> rcases le_total (v : ℝ) hi with h2 | h2 <;>
      simp only [max_def, min_def] <;> split_ifs <;> linarith
  rw [this]; ring

lemma clamp_relu (h : 0 ≤ s) (hc : lo ≤ hi) {v : ℤ} (hv : v ≤ hi) :
    (s : ℝ) * (((IntGraph.clampI lo hi v : ℤ) : ℝ) - ((lo : ℚ) : ℝ)) =
      max 0 ((s : ℝ) * ((v : ℝ) - ((lo : ℚ) : ℝ))) := by
  have hv' : (v : ℝ) ≤ hi := by exact_mod_cast hv
  rw [clamp_two h hc, mul_max' h (((v : ℝ) - ((hi : ℚ) : ℝ)))]
  push_cast
  rw [max_eq_left (a := (0 : ℝ)) (b := (v : ℝ) - hi) (by linarith)]
  ring

lemma clamp_flip (h : 0 ≤ s) (hc : lo ≤ hi) (v : ℤ) :
    ((-s : ℚ) : ℝ) * (((IntGraph.clampI lo hi v : ℤ) : ℝ) - ((hi : ℚ) : ℝ)) =
      max 0 (((-1 : ℚ) : ℝ) * max 0 ((s : ℝ) * ((v : ℝ) - ((lo : ℚ) : ℝ))) +
        ((s * (hi - lo) : ℚ) : ℝ)) := by
  have hc' : (lo : ℝ) ≤ hi := by exact_mod_cast hc
  rw [mul_max' h, clampI_cast, show ((-1 : ℚ) : ℝ) * ((s : ℝ) * max 0 ((v : ℝ) - ((lo : ℚ) : ℝ))) +
    ((s * (hi - lo) : ℚ) : ℝ) = s * ((hi : ℝ) - lo - max 0 ((v : ℝ) - lo)) by push_cast; ring,
    mul_max' h]
  push_cast
  have : max 0 ((hi : ℝ) - lo - max 0 ((v : ℝ) - lo)) = hi - max (lo : ℝ) (min (hi : ℝ) v) := by
    rcases le_total (v : ℝ) lo with h1 | h1 <;> rcases le_total (v : ℝ) hi with h2 | h2 <;>
      simp only [max_def, min_def] <;> split_ifs <;> linarith
  rw [this]; ring

end Clamp

lemma getD_append_left {α : Type} {a b : Array α} {j : ℕ} {d : α} (h : j < a.size) :
    (a ++ b).getD j d = a.getD j d := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_append, h]

lemma getD_append_right {α : Type} {a b : Array α} {j : ℕ} {d : α} (h : a.size ≤ j) :
    (a ++ b).getD j d = b.getD (j - a.size) d := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_append, show ¬ j < a.size by omega]

lemma at0_append_left {a b : Array ℝ} {j : ℕ} (h : j < a.size) : at0 (a ++ b) j = at0 a j :=
  getD_append_left h

lemma at0_append_right {a b : Array ℝ} {j : ℕ} (h : a.size ≤ j) :
    at0 (a ++ b) j = at0 b (j - a.size) := getD_append_right h

/-- A law times a scale is near its real factor, within the bound of `Env.lawErrs`. -/
lemma law_near {L : Law} (hv : L.valid = true) {x B : ℤ} (hx : |x| ≤ B) (s z0 z : ℚ) :
    |(s : ℝ) * (((L.run x : ℤ) : ℝ) + z0 - z) - (((s * mkRat L.slope.1 L.slope.2 : ℚ) : ℝ) * x +
      ((s * (z0 - z) : ℚ) : ℝ))| ≤
      |((Float.qabs s * L.err B / L.slope.2 : ℚ) : ℝ)| := by
  have h := Law.near hv hx
  have hq := Law.slope_pos hv
  have hq' : (0 : ℝ) < L.slope.2 := by exact_mod_cast hq
  have h' : |((L.slope.2 : ℝ)) * L.run x - L.slope.1 * x| ≤ L.err B := by exact_mod_cast h
  have he : (0 : ℝ) ≤ L.err B := (abs_nonneg _).trans h'
  rw [Rat.mkRat_eq_div, Float.qabs_eq]
  push_cast
  rw [abs_div, abs_mul, abs_abs, abs_of_nonneg he, abs_of_pos hq', mul_div_assoc,
    show (s : ℝ) * ((L.run x : ℝ) + z0 - z) - (s * (L.slope.1 / L.slope.2) * x + s * (z0 - z)) =
      s * ((L.slope.2 * L.run x - L.slope.1 * x) / L.slope.2) by field_simp; ring, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_div, abs_of_pos hq']
  exact div_le_div_of_nonneg_right h' hq'.le

lemma map_congr' {α β : Type} {x : Array α} {f g : α → β} (h : ∀ v, f v = g v) :
    x.map f = x.map g := by simp [h]

/-- The maximum over a group of scaled entries. -/
lemma gmaxR_scaled {s z : ℝ} (hs : 0 ≤ s) (v : Array ℤ) {g : Array ℕ} (hg : 0 < g.size)
    (hi : ∀ j ∈ g, j < v.size) :
    gmaxR (v.map fun a : ℤ => s * ((a : ℝ) - z)) g = s * (((IntGraph.gmaxI v g : ℤ) : ℝ) - z) := by
  have e : ∀ j ∈ g, at0 (v.map fun a : ℤ => s * ((a : ℝ) - z)) j =
      s * (((at0 v j : ℤ) : ℝ) - z) := fun j hj => by rw [at0_map, ite_eq_left (hi j hj)]
  refine le_antisymm ?_ ?_
  · obtain ⟨j, hj, h⟩ := GraphProof.gmaxR_mem (v.map fun a : ℤ => s * ((a : ℝ) - z)) (g := g)
      (by intro h0; simp [← Array.length_toList, h0] at hg)
    rw [h, e j (by simpa using hj)]
    have : at0 v j ≤ IntGraph.gmaxI v g := IntGraph.le_gmaxI v (by simpa using hj)
    have : ((at0 v j : ℤ) : ℝ) ≤ IntGraph.gmaxI v g := by exact_mod_cast this
    exact mul_le_mul_of_nonneg_left (by linarith) hs
  · obtain ⟨j, hj, h⟩ := IntGraph.gmaxI_mem v hg
    rw [h, ← e j hj]
    exact GraphProof.le_gmaxR _ hj

/-- A requantisation is an affine map with an error. -/
lemma make_requant (H : Holds E refs vs) {V : Array (Array ℝ)} {links : Array Link}
    (hV : ∀ (p : ℕ) (L : Link), links[p]? = some L → node V p = L.value E refs vs) {p k : ℕ}
    {s z : ℚ}
    {L : Link} {op : GOp} (hm : E.make links (.requant p k s z) = some (L, op)) :
    Near op V (L.value E refs vs) := by
  simp only [Env.make] at hm
  split at hm
  · rename_i c laws z0 hk
    split at hm
    · rename_i r hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
      obtain ⟨h1, h2, h3⟩ := through_spec H hV hr
      obtain ⟨k1, k2, k3⟩ := H.nextI hk
      have hsz : (val vs (k + 1)).size = laws.size := by rw [k1]; simp [IOp.eval, k2]
      refine affine_near h2 (by simp only [Link.value, Array.size_map]; omega) fun j hj => ?_
      have hj1 : j < laws.size := by omega
      rw [h3 j hj, Link.value, at0_map, ite_eq_left (by omega)]
      have hval : at0 (val vs (k + 1)) j = z0 + (laws.getD j default).run (at0 (val vs c) j) := by
        rw [k1, IOp.eval, at0_zipWith, dite_eq_left_of_eq_true (eq_true ⟨hj1, by omega⟩),
          IntGraph.getD_mem hj1, at0_eq (val vs c),
          dite_eq_left_of_eq_true (eq_true (show j < (val vs c).size by omega))]
      have hvalid : (laws.getD j default).valid = true := by
        rw [IntGraph.getD_mem hj1]; exact k3 _ (Array.getElem_mem hj1)
      have hb := (H.inv c).2.2 j
      have hB : |at0 (val vs c) j| ≤ max ((at0 (IntGraph.boxOf E.bs c).1 j).natAbs : ℤ)
          ((at0 (IntGraph.boxOf E.bs c).2 j).natAbs : ℤ) := by
        rw [abs_le]; omega
      have he : at0 (E.lawErrs c laws s) j = Float.qabs s * (laws.getD j default).err
          (max ((at0 (IntGraph.boxOf E.bs c).1 j).natAbs : ℤ)
            ((at0 (IntGraph.boxOf E.bs c).2 j).natAbs : ℤ)) / (laws.getD j default).slope.2 := by
        simp [Env.lawErrs, at0_eq (Array.mapIdx _ _), hj1, IntGraph.getD_mem hj1]
      rw [he, hval]
      have := law_near hvalid hB s z0 z
      push_cast at this ⊢
      rwa [show ((z0 : ℝ) + ((laws.getD j default).run (at0 (val vs c) j) : ℤ)) =
        ((laws.getD j default).run (at0 (val vs c) j) : ℤ) + z0 by ring]
    · simp at hm
  · simp at hm

/-- The sums: of zeros and a node, of two integer nodes, of the parts of a clamp. -/
lemma make_add (H : Holds E refs vs) {V : Array (Array ℝ)} {links : Array Link}
    (hV : ∀ (p : ℕ) (L : Link), links[p]? = some L → node V p = L.value E refs vs) {p q k : ℕ}
    {L : Link} {op : GOp} (hm : E.make links (.add p q k) = some (L, op)) :
    Near op V (L.value E refs vs) := by
  simp only [Env.make] at hm
  split at hm
  · rename_i i n hp hq
    split_ifs at hm with hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
    refine near_of_eq (ext_at0 ?_ fun j => ?_)
    · simp [GOp.evalR, hV p _ hp, hV q _ hq, Link.value, H.size, hc]
    · simp only [GOp.evalR, hV p _ hp, hV q _ hq, Link.value]
      rw [at0_zipWith', H.size, hc]
      by_cases hj : j < n
      · simp [hj, at0_eq (Array.replicate n (0 : ℝ))]
      · rw [GraphProof.at0_out (by rw [H.size]; omega)]; simp [hj]
  · rename_i a s z b s' z' hp hq
    split at hm
    · rename_i a' b' bits hk
      split_ifs at hm with hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
      obtain ⟨k1, k2⟩ := H.nextI hk
      refine near_of_eq ?_
      simp only [GOp.evalR, hV p _ hp, hV q _ hq, Link.value, k1, IOp.eval]
      refine Array.ext (by simp) fun j h1 h2 => ?_
      simp; ring
    · simp at hm
  · rename_i i s c a b i' s' c' a' b' hp hq
    split at hm
    · rename_i src lo hi hk
      split_ifs at hm with hc
      obtain ⟨⟨rfl, rfl, rfl, h0⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
      obtain ⟨k1, k2⟩ := H.nextI hk
      refine near_of_eq ?_
      simp only [GOp.evalR, hV p _ hp, hV q _ hq, Link.value, k1, IOp.eval]
      refine Array.ext (by simp) fun j h1 h2 => ?_
      simp only [Array.getElem_map, Array.getElem_zipWith]
      exact clamp_two h0 k2 _
    · simp at hm
  · rename_i i s z i' s' c a b hp hq
    split_ifs at hm with hc
    obtain ⟨rfl, rfl, h0, rfl, rfl⟩ := hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
    refine near_of_eq ?_
    simp only [GOp.evalR, hV p _ hp, hV q _ hq, Link.value]
    refine Array.ext (by simp) fun j h1 h2 => ?_
    simp only [Array.getElem_map, Array.getElem_zipWith]
    exact clamp_low h0 _ _ _
  · rename_i i h' s z i' s' c a b hp hq
    split at hm
    · rename_i src lo hi hk
      split_ifs at hm with hc
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl, h0, rfl, rfl, rfl⟩ := hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
      obtain ⟨k1, k2⟩ := H.nextI hk
      refine near_of_eq ?_
      simp only [GOp.evalR, hV p _ hp, hV q _ hq, Link.value, k1, IOp.eval]
      refine Array.ext (by simp) fun j h1 h2 => ?_
      simp only [Array.getElem_map, Array.getElem_zipWith]
      exact clamp_high h0 k2 _ _
    · simp at hm
  · simp at hm

/-- A ReLU gives a clamp, or a part of it. -/
lemma make_relu (H : Holds E refs vs) {V : Array (Array ℝ)} {links : Array Link}
    (hV : ∀ (p : ℕ) (L : Link), links[p]? = some L → node V p = L.value E refs vs) {p k : ℕ}
    {L : Link} {op : GOp} (hm : E.make links (.relu p k) = some (L, op)) :
    Near op V (L.value E refs vs) := by
  simp only [Env.make] at hm
  split at hm
  · rename_i i s c src lo hi hp hk
    split_ifs at hm with hc
    · obtain ⟨rfl, rfl, h0, hb⟩ := hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
      obtain ⟨k1, k2⟩ := H.nextI hk
      refine near_of_eq ?_
      simp only [GOp.evalR, hV p _ hp, Link.value, k1, IOp.eval]
      refine Array.ext (by simp) fun j h1 h2 => ?_
      have hj : j < (val vs i).size := by simpa using h1
      simp only [Array.getElem_map]
      have a1 := at0_all hb (j := j) (by rw [(H.inv i).2.1]; exact hj)
      have a2 := ((H.inv i).2.2 j).2
      rw [at0_eq (val vs i), dite_eq_left_of_eq_true (eq_true hj)] at a2
      simp only [decide_eq_true_eq] at a1
      exact clamp_relu h0 k2 (by omega)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
      exact near_of_eq (by simp [GOp.evalR, hV p _ hp, Link.value, Function.comp_def])
  · rename_i hp _
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
    exact near_of_eq (by simp [GOp.evalR, hV p _ hp, Link.value, Function.comp_def])
  · rename_i i s c a b src lo hi hp hk
    split_ifs at hm with hc
    obtain ⟨rfl, rfl, h0, rfl, rfl⟩ := hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
    obtain ⟨k1, k2⟩ := H.nextI hk
    refine near_of_eq ?_
    simp only [GOp.evalR, hV p _ hp, Link.value, k1, IOp.eval]
    refine Array.ext (by simp) fun j h1 h2 => ?_
    simp only [Array.getElem_map]
    exact clamp_flip h0 k2 _
  · simp at hm

/-- The outputs of the integer network. -/
lemma make_left (H : Holds E refs vs) {V : Array (Array ℝ)} {links : Array Link}
    (hV : ∀ (p : ℕ) (L : Link), links[p]? = some L → node V p = L.value E refs vs) {p : ℕ}
    {L : Link} {op : GOp} (hm : E.make links (.left p) = some (L, op)) :
    Near op V (L.value E refs vs) := by
  simp only [Env.make] at hm
  split at hm
  · rename_i i s z hp
    split_ifs at hm with hc
    obtain ⟨h1, h2⟩ := hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
    have n1 : (val vs E.iops.size).size = E.isize E.iops.size := (H.isize _).symm
    have n2 : (node refs E.ref.size).size = E.isize E.iops.size := by rw [H.size, h2]
    generalize E.isize E.iops.size = n at *
    refine affine_exact (by simp [idRows]) (by simp [idRows, Link.value, n1, n2]) fun j hj => ?_
    have hj : j < n + n := by simpa [idRows] using hj
    rw [at0_replicate, ite_eq_left hj, Rat.cast_zero, zero_add, Link.value]
    by_cases hn : j < n
    · rw [getD_append_left (by simpa [idRows] using hn), getD_idRows 1 hn, sdotR_one,
        at0_append_left (by simpa [n1] using hn), hV p _ hp, Link.value, H.same h1]
      simp
    · rw [getD_append_right (by simp [idRows]; omega), at0_append_right (by simp [n1]; omega)]
      simp [idRows, n1, at0_map, Array.getD_eq_getD_getElem?, sdotR_none,
        show j - n < n by omega]
  · simp at hm

/-- The outputs of the original network. -/
lemma make_right (H : Holds E refs vs) {V : Array (Array ℝ)} {links : Array Link}
    (hV : ∀ (p : ℕ) (L : Link), links[p]? = some L → node V p = L.value E refs vs) {p q : ℕ}
    {L : Link} {op : GOp} (hm : E.make links (.right p q) = some (L, op)) :
    Near op V (L.value E refs vs) := by
  simp only [Env.make] at hm
  split at hm
  · rename_i i s z l r hp hq
    split_ifs at hm with hc
    obtain ⟨rfl, h2⟩ := hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
    have n2 : (node refs E.ref.size).size = E.sizes.getD E.ref.size 0 := H.size _
    have n1 : (val vs E.iops.size).size = E.sizes.getD E.ref.size 0 := by rw [← H.isize, h2]
    generalize E.sizes.getD E.ref.size 0 = n at *
    refine affine_exact (by simp [idRows]) (by simp [idRows, Link.value, n1, n2]) fun j hj => ?_
    have hj : j < n + n := by simpa [idRows] using hj
    rw [at0_replicate, ite_eq_left hj, Rat.cast_zero, zero_add, Link.value]
    by_cases hn : j < n
    · rw [getD_append_left (by simpa using hn), at0_append_left (by simpa [n1] using hn)]
      simp [n1, at0_map, Array.getD_eq_getD_getElem?, sdotR_none, hn]
    · rw [getD_append_right (by simp; omega), at0_append_right (by simp [n1]; omega)]
      simp only [Array.size_replicate, Array.size_map, n1]
      rw [getD_idRows 1 (by omega), sdotR_one, hV p _ hp, Link.value]
      simp
  · simp at hm

/-- **Every node of the joint graph means what it says**: the vector of its `Link` is the output of
its operation, within the bounds on its errors, when the nodes before it mean what they say. -/
theorem make_near (H : Holds E refs vs) {V : Array (Array ℝ)} {links : Array Link}
    (hV : ∀ (p : ℕ) (L : Link), links[p]? = some L → node V p = L.value E refs vs) {h : How}
    {L : Link} {op : GOp} (hm : E.make links h = some (L, op)) :
    Near op V (L.value E refs vs) := by
  cases h with
  | copy p =>
    simp only [Env.make] at hm
    split at hm
    · rename_i i hl
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
      refine diag_near (H.size i) fun j _ => ?_
      rw [hV p _ hl]; simp
    · simp at hm
  | ref i p q =>
    simp only [Env.make] at hm
    split_ifs at hm with hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
    refine near_of_eq ?_
    rw [Link.value, fromNodes_eval _ (hV p _ hc.2.1) (hV q _ hc.2.2), H.next i hc.1]
  | zero p n =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
    refine affine_exact (by simp) (by simp [Link.value]) fun j hj => ?_
    have hj : j < n := by simpa using hj
    simp [Link.value, at0_eq, Array.getD_eq_getD_getElem?, hj, sdotR_none]
  | quant p =>
    simp only [Env.make] at hm
    split_ifs at hm with hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
    have hs : (0 : ℝ) < E.s := by exact_mod_cast hc.2
    refine affine_near (by simp [idRows]) (by simp [idRows, Link.value, H.insize, H.size])
      fun j hj => ?_
    have hj : j < E.sizes.getD 0 0 := by simpa [idRows] using hj
    have hj' : j < (node refs 0).size := by rw [H.size]; exact hj
    rw [getD_idRows 1 hj, sdotR_one, hV p _ hc.1, at0_replicate, at0_replicate, ite_eq_left hj,
      ite_eq_left hj, Link.value, Link.value, at0_map, ite_eq_left (by rw [H.insize]; exact hj')]
    have := H.input j hj'
    rw [show (E.s : ℝ) * ((at0 (val vs 0) j : ℤ) - E.z) -
        ((0 : ℚ) + (1 : ℚ) * at0 (node refs 0) j) =
        E.s * (((at0 (val vs 0) j : ℤ) : ℝ) - E.z - at0 (node refs 0) j / E.s) by
        push_cast; field_simp; ring, abs_mul]
    push_cast
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (this.trans (le_abs_self _)) (abs_nonneg _)
  | lin p i s z =>
    simp only [Env.make] at hm
    split at hm
    · rename_i r hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
      obtain ⟨h1, h2, h3⟩ := through_spec H hV hr
      refine affine_exact h2 (by simp [Link.value, h1]) fun j hj => ?_
      rw [h3 j hj, Link.value, at0_map, ite_eq_left (by omega)]
      push_cast; ring
    · simp at hm
  | requant p k s z => exact make_requant H hV hm
  | add p q k => exact make_add H hV hm
  | pool p k =>
    simp only [Env.make] at hm
    split at hm
    · rename_i i s z src groups hp hk
      split_ifs at hm with hc
      obtain ⟨h1, h0, hg⟩ := hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
      refine near_of_eq ?_
      simp only [GOp.evalR, hV p _ hp, Link.value, (H.nextI hk).1, IOp.eval, Array.map_map]
      refine Array.map_congr_left fun g hg' => ?_
      have := Array.all_eq_true_iff_forall_mem.1 hg g hg'
      simp only [Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true_iff_forall_mem] at this
      rw [Function.comp_apply, H.same h1]
      refine (gmaxR_scaled (by exact_mod_cast h0) _ this.1 fun j hj => ?_).symm
      rw [← H.same h1, ← H.isize]; exact this.2 j hj
    · simp at hm
  | relu p k => exact make_relu H hV hm
  | scale p a b =>
    simp only [Env.make] at hm
    split at hm
    · rename_i i s c a' b' hp
      split_ifs at hm with hc
      obtain ⟨rfl, rfl⟩ := hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
      refine diag_near (by simp [Link.value, H.isize]) fun j hj => ?_
      rw [H.isize] at hj
      rw [hV p _ hp, Link.value, Link.value, at0_map, at0_map, ite_eq_left hj, ite_eq_left hj]
      push_cast; ring
    · simp at hm
  | left p => exact make_left H hV hm
  | right p q => exact make_right H hV hm
  | both p q =>
    simp only [Env.make] at hm
    split at hm
    · rename_i s z s' z' hp hq
      split_ifs at hm with hc
      obtain ⟨rfl, rfl⟩ := hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
      refine near_of_eq ?_
      simp only [GOp.evalR, hV p _ hp, hV q _ hq, Link.value]
      refine Array.ext (by simp) fun j h1 h2 => ?_
      simp only [Array.getElem_zipWith, Array.getElem_append, Array.size_map, Array.getElem_map]
      split_ifs <;> simp
    · simp at hm

/-! ### The joint graph -/

/-- The nodes `r.1` mean what they say, each made by its operation in `r.2`, for any vectors that
agree with them. -/
def Made (E : Env) (refs : Array (Array ℝ)) (vs : Array (Array ℤ)) (r : Array Link × Array GOp) :
    Prop :=
  r.1.size = r.2.size + 1 ∧ r.1[0]? = some (.ref 0) ∧ ∀ V : Array (Array ℝ),
    (∀ (p : ℕ) (L : Link), r.1[p]? = some L → node V p = L.value E refs vs) →
    ∀ i < r.2.size, Near (r.2.getD i default) V (node V (i + 1))

lemma assemble_made (H : Holds E refs vs) : ∀ (hs : List How) (r r' : Array Link × Array GOp),
    E.assemble hs r = some r' → Made E refs vs r → Made E refs vs r'
  | [], r, r', h, hr => by
    obtain rfl := Option.some.inj h; exact hr
  | a :: hs, r, r', h, ⟨h1, h2, h3⟩ => by
    rw [Env.assemble] at h
    split at h
    · rename_i q hq
      refine assemble_made H hs _ r' h ⟨by simp [h1], ?_, fun V hV i hi => ?_⟩
      · rw [Array.getElem?_push, ite_eq_right (by omega), h2]
      · have hV' : ∀ (p : ℕ) (L : Link), r.1[p]? = some L → node V p = L.value E refs vs :=
          fun p L hp => hV p L (by
            have := (Array.getElem?_eq_some_iff.1 hp).1
            rw [Array.getElem?_push, ite_eq_right (by omega), hp])
        dsimp only at hi ⊢
        rw [Array.size_push] at hi
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_push]
        split_ifs with hc
        · have hn := hV (i + 1) q.1 (by rw [Array.getElem?_push, h1, hc]; simp)
          rw [hn]
          exact make_near H hV' hq
        · rw [← Array.getD_eq_getD_getElem?]
          exact h3 V hV' i (by omega)
    · simp at h

/-! ### The two networks at one input -/

lemma outSize_eq {vals : Array (Array ℝ)} {S : Array ℕ}
    (h : ∀ i, (node vals i).size = S.getD i 0) (op : GOp) :
    (op.evalR vals).size = outSize S op := by
  cases op <;> simp [GOp.evalR, outSize, h, softR, ofRows_size]

lemma sizesOf_eq (ops : List GOp) : ∀ (vals : Array (Array ℝ)) (S : Array ℕ),
    vals.size = S.size → (∀ i, (node vals i).size = S.getD i 0) →
    ∀ i, (node (ops.foldl (fun vals op => vals.push (op.evalR vals)) vals) i).size =
      (ops.foldl (fun S op => S.push (outSize S op)) S).getD i 0 := by
  induction ops with
  | nil => intro vals S _ h; exact h
  | cons op ops ih =>
    intro vals S h0 h
    refine ih _ _ (by simp [h0]) fun i => ?_
    rw [GraphProof.node_push, Array.getD_eq_getD_getElem?, Array.getElem?_push, h0]
    split_ifs
    · rw [outSize_eq h]; rfl
    · rw [h i, Array.getD_eq_getD_getElem?]

/-- **The integers `q` are the quantised input `x`**: each is `clamp(qlo, qhi, m)` for an integer
`m` within `e` of `z + x / s`. A rounding to nearest of the exact quotient has `e = 1/2`. -/
def Quantised (Q : Query) (x : Array ℝ) (q : Array ℤ) : Prop :=
  q.size = x.size ∧ ∀ j < x.size, ∃ m : ℤ, |(m : ℝ) - (Q.z + at0 x j / Q.s)| ≤ Q.e ∧
    at0 q j = IntGraph.clampI Q.qlo Q.qhi m

/-- The vectors of the integer network with the clamp of its input in front. -/
def front (m : Array ℤ) (vs : Array (Array ℤ)) : Array (Array ℤ) := #[m] ++ vs

lemma front_zero (m : Array ℤ) (vs : Array (Array ℤ)) : val (front m vs) 0 = m := by
  simp [front, val, Array.getD_eq_getD_getElem?]

lemma front_succ (m : Array ℤ) (vs : Array (Array ℤ)) (i : ℕ) :
    val (front m vs) (i + 1) = val vs i := by
  simp [front, val, Array.getD_eq_getD_getElem?, Array.getElem?_append]

lemma shiftSrc_eval (m : Array ℤ) (vs : Array (Array ℤ)) (op : IOp) :
    (shiftSrc op).eval (front m vs) = op.eval vs := by
  cases op <;> simp only [shiftSrc, IOp.eval, front_succ]

lemma shiftSrc_fits (m : Array ℤ) (vs : Array (Array ℤ)) (op : IOp) :
    (shiftSrc op).Fits (front m vs) ↔ op.Fits vs := by
  cases op <;> simp only [shiftSrc, IOp.Fits, front_succ]

lemma shiftSrc_reads (op : IOp) : (shiftSrc op).reads = op.reads.map (· + 1) := by
  cases op <;> rfl

variable {Q : Query}

lemma iops_size : Q.iops.size = Q.ops.size + 1 := by simp [Query.iops, Nat.add_comm]

lemma iops_zero : Q.iops.getD 0 default = .clamp 0 Q.qlo Q.qhi := by
  simp [Query.iops, Array.getD_eq_getD_getElem?]

lemma iops_succ {i : ℕ} (h : i < Q.ops.size) :
    Q.iops.getD (i + 1) default = shiftSrc (Q.ops.getD i default) := by
  simp [Query.iops, Array.getD_eq_getD_getElem?, Array.getElem?_append, h]

/-- The box of the quantised input holds it. -/
lemma ibox_mem {x : Array ℝ} (hs : 0 < Q.s) (hx : BoxA Q.lo Q.hi x) {m : Array ℤ}
    (h1 : m.size = x.size)
    (h2 : ∀ j < x.size, |((at0 m j : ℤ) : ℝ) - (Q.z + at0 x j / Q.s)| ≤ Q.e) :
    IntGraph.BoxI Q.ibox m := by
  obtain ⟨b1, b2, b3⟩ := hx
  have hs' : (0 : ℝ) < Q.s := by exact_mod_cast hs
  refine ⟨by simp [Query.ibox, b1, h1], by simp [Query.ibox, b2, h1], fun j => ?_⟩
  simp only [Query.ibox]
  rw [at0_map, at0_map, b1, b2]
  by_cases hj : j < x.size
  · rw [ite_eq_left hj, ite_eq_left hj]
    have a := abs_le.1 (h2 j hj)
    have c1 := div_le_div_of_nonneg_right (b3 j).1 hs'.le
    have c2 := div_le_div_of_nonneg_right (b3 j).2 hs'.le
    constructor
    · rw [Rat.ceil_le_iff, ← Rat.cast_le (K := ℝ)]
      push_cast; linarith [a.1]
    · rw [Rat.le_floor_iff, ← Rat.cast_le (K := ℝ)]
      push_cast; linarith [a.2]
  · rw [ite_eq_right hj, ite_eq_right hj, IntGraph.at0_out (by omega)]; simp

/-- What the checker knows before it makes the joint graph is true of the two networks at every
input of the box. -/
theorem env_holds {E : Env} (h : Q.env = some E) (hs : 0 < Q.s) {x : Array ℝ}
    (hx : BoxA Q.lo Q.hi x) {q : Array ℤ} (hq : Quantised Q x q) :
    ∃ m : Array ℤ, Holds E (gRun Q.ref.toList x) (front m (IntGraph.run Q.ops q)) ∧
      ∀ i < Q.ops.size, (Q.ops.getD i default).Fits (IntGraph.run Q.ops q) := by
  obtain ⟨q1, q2⟩ := hq
  choose f hf1 hf2 using q2
  let m : Array ℤ := (Array.range x.size).map fun j => if hj : j < x.size then f j hj else 0
  have hm : ∀ j (hj : j < x.size), at0 m j = f j hj := fun j hj => by
    simp only [m]; rw [at0_rangeMap, ite_eq_left hj, dite_eq_left_of_eq_true (eq_true hj)]
  have hms : m.size = x.size := by simp [m]
  have hbox := ibox_mem (Q := Q) hs hx hms fun j hj => by rw [hm j hj]; exact hf1 j hj
  unfold Query.env at h
  cases hw : IntGraph.forward Q.iops Q.ibox.1 Q.ibox.2 Q.iops.size with
  | none => simp [hw] at h
  | some bs =>
    simp only [hw] at h
    split_ifs at h with hc
    obtain rfl := Option.some.inj h
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨c1, c2⟩, c3⟩ := hc
    have hb : ∀ i < Q.iops.size, ∀ s ∈ (Q.iops.getD i default).reads, s ≤ i := by
      simpa only [IntGraph.wellFormed, List.all_eq_true, List.mem_range, decide_eq_true_eq] using c1
    have hwf : IntGraph.wellFormed Q.ops = true := by
      simp only [IntGraph.wellFormed, List.all_eq_true, List.mem_range, decide_eq_true_eq]
      intro i hi s hs'
      have := hb (i + 1) (by rw [iops_size]; omega) (s + 1)
        (by rw [iops_succ hi, shiftSrc_reads]; exact List.mem_map_of_mem hs')
      omega
    set vs := front m (IntGraph.run Q.ops q) with hvs
    have hn : ∀ i < Q.iops.size, val vs (i + 1) = (Q.iops.getD i default).eval vs := by
      intro i hi
      rw [hvs, front_succ]
      cases i with
      | zero =>
        rw [iops_zero, IntGraph.run_zero, IOp.eval, front_zero]
        refine Array.ext (by simp [hms, q1]) fun j h1 h2 => ?_
        have hj : j < x.size := by omega
        have := hf2 j hj
        rw [at0_eq, dite_eq_left_of_eq_true (eq_true h1), ← hm j hj, at0_eq,
          dite_eq_left_of_eq_true (eq_true (show j < m.size by omega))] at this
        simpa using this
      | succ i =>
        rw [iops_size] at hi
        rw [iops_succ (by omega), shiftSrc_eval]
        exact IntGraph.run_next hwf q i (by omega)
    obtain ⟨g1, g2, g3⟩ := IntGraph.forward_inv hb hn (l := Q.ibox.1) (u := Q.ibox.2)
      (by rw [hvs, front_zero]; exact hbox) _ le_rfl bs hw
    have hsize : vs.size = Q.iops.size + 1 := by
      simp [hvs, front, IntGraph.run_size, iops_size]; omega
    have hB : IntGraph.Inv bs vs := fun k => by
      rcases Nat.lt_or_ge Q.iops.size k with hk | hk
      · have e1 : IntGraph.boxOf bs k = (#[], #[]) := by
          simp [IntGraph.boxOf, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_none (by omega : bs.size ≤ k)]
        have e2 : val vs k = #[] := by
          simp [val, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_none (by omega : vs.size ≤ k)]
        rw [e1, e2]; exact IntGraph.boxI_empty
      · exact g2 k hk
    have h0 : node (gRun Q.ref.toList x) 0 = x :=
      ((GraphProof.foldl_node Q.ref.toList #[x]).2 0 (by simp)).trans (by simp [node])
    refine ⟨m, ⟨GraphProof.step_gRun c3 x, fun i => ?_, ⟨hb, hn, fun i hi => (g3 i hi).1,
      fun i hi s z rows b bits he row hr p hp => ?_⟩, hB, ?_, fun j hj => ?_⟩, fun i hi => ?_⟩
    · refine sizesOf_eq Q.ref.toList #[x] #[Q.lo.size] rfl (fun i => ?_) i
      cases i <;> simp [node, Array.getD_eq_getD_getElem?, hx.1]
    · have hmem : (Q.iops.getD i default) ∈ Q.iops := by
        rw [IntGraph.getD_mem hi]; exact Array.getElem_mem hi
      have := (Array.all_eq_true_iff_forall_mem.1 c2) _ hmem
      rw [he] at this
      simp only [Array.all_eq_true_iff_forall_mem, decide_eq_true_eq] at this
      have := this row hr p hp
      rwa [(hB s).1] at this
    · rw [front_zero, h0, hms]
    · rw [h0] at hj ⊢
      rw [front_zero, hm j hj, sub_sub]
      exact hf1 j hj
    · have := (g3 (i + 1) (by rw [iops_size]; omega)).2
      rwa [iops_succ hi, hvs, shiftSrc_fits] at this

/-! ### Soundness -/

lemma rowL_append : ∀ (a b : List ℚ) (j : ℕ) (y : Array ℝ),
    rowL j (a ++ b) y = rowL j a y + rowL (j + a.length) b y
  | [], b, j, y => by simp [rowL]
  | c :: a, b, j, y => by
    simp only [List.cons_append, rowL, rowL_append a b (j + 1) y, List.length_cons]
    rw [show j + 1 + a.length = j + (a.length + 1) by omega]; ring

lemma rowL_congr {y y' : Array ℝ} : ∀ (a : List ℚ) (j j' : ℕ),
    (∀ t < a.length, at0 y (j + t) = at0 y' (j' + t)) → rowL j a y = rowL j' a y'
  | [], _, _, _ => rfl
  | c :: a, j, j', h => by
    have h0 := h 0 (by simp)
    simp only [Nat.add_zero] at h0
    rw [rowL, rowL, h0, rowL_congr a (j + 1) (j' + 1) fun t ht => by
      have := h (t + 1) (by simpa using ht)
      rwa [show j + 1 + t = j + (t + 1) by omega, show j' + 1 + t = j' + (t + 1) by omega]]

/-- The real numbers that the outputs of the integer network stand for. -/
noncomputable def Query.real (Q : Query) (q : Array ℤ) : Array ℝ :=
  (IntGraph.out Q.ops q).map fun v : ℤ => (Q.so : ℝ) * ((v : ℝ) - Q.zo)

/-- **What a passing check of the joint graph says of a run** from an input of the box. -/
lemma treeOk_sound {Q : GraphProof.Query} {t : GraphProof.Tree} {tw : List (ℕ × ℕ)}
    (h : treeOk Q t tw = true) {V : Array (Array ℝ)} (hR : Run gapA Q.ops V)
    (hs : V.size ≤ Q.ops.size + 1) (hx : BoxA Q.lo Q.hi (node V 0)) (ha : Q.any = []) :
    ∀ k < Q.claims.length,
      dotR (Q.claims.getD k ([], 0)).1 (node V Q.ops.size) ≤ (Q.claims.getD k ([], 0)).2 := by
  unfold treeOk at h
  dsimp only at h
  cases hf : GraphProof.forward gapA Q.ops (GraphProof.tabOf Q.ops) Q.lo Q.hi Q.ops.size with
  | none => simp [hf] at h
  | some s =>
    simp only [hf, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hS := GraphProof.forward_good hR hs hx hf h1.2
    have hT := GraphFast.rowsOk_twinsOf (ops := Q.ops) tw
    have hV : ∀ v ∈ Q.any, ¬ GraphProof.Holds v (node V 0) (node V Q.ops.size) := by simp [ha]
    rw [GraphFast.allParts_eq] at h3
    refine (GraphFast.tree_ok hR hT hV t s [] [] false hS (fun x hx => ?_) h3).2
    split at h2
    · next he => rw [he] at hx; simp at hx
    · exact GraphFast.todoOk_ok hR hV (GraphFast.knownOf_ok hT (GraphFast.opOk_of_run hR) hS)
        h2 x hx

/-- What a passing check says of the two networks at one input of the box. -/
lemma check_run {hs : List How} {tw : List (ℕ × ℕ)} {t : GraphProof.Tree}
    (h : check Q hs tw t = true) {x : Array ℝ} (hx : BoxA Q.lo Q.hi x) {q : Array ℤ}
    (hq : Quantised Q x q) :
    ((IntGraph.out Q.ops q).size = Q.n ∧
      ∀ c ∈ Q.claims, dotR c.a (Q.real q) + dotR c.b (gEval Q.ref.toList x) ≤ c.d) ∧
      ∀ i < Q.ops.size, (Q.ops.getD i default).Fits (IntGraph.run Q.ops q) := by
  unfold check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hs0, hlen⟩, h⟩ := h
  cases he : Q.env with
  | none => simp [he] at h
  | some E =>
    simp only [he, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hn, h⟩ := h
    obtain ⟨m, H, hfit⟩ := env_holds he hs0 hx hq
    refine ⟨?_, hfit⟩
    have e1 : E.iops = Q.iops ∧ E.ref = Q.ref := by
      unfold Query.env at he
      split at he
      · simp at he
      · split_ifs at he
        obtain rfl := Option.some.inj he
        exact ⟨rfl, rfl⟩
    set vs := front m (IntGraph.run Q.ops q) with hvs
    set refs := gRun Q.ref.toList x with hrefs
    have h0 : node refs 0 = x :=
      ((GraphProof.foldl_node Q.ref.toList #[x]).2 0 (by simp)).trans (by simp [node])
    have hout : val vs E.iops.size = IntGraph.out Q.ops q := by
      rw [e1.1, iops_size, hvs, front_succ]; rfl
    have hrout : node refs E.ref.size = gEval Q.ref.toList x := by
      rw [e1.2, hrefs]; simp [gEval]
    have hsz : (IntGraph.out Q.ops q).size = Q.n := by rw [← hout, ← H.isize, hn]
    refine ⟨hsz, ?_⟩
    split at h
    · simp at h
    · rename_i links ops ha
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hl, hck⟩ := h
      obtain ⟨m1, m2, m3⟩ := assemble_made H hs _ _ ha
        ⟨rfl, rfl, fun V _ i hi => absurd hi (by simp)⟩
      set V : Array (Array ℝ) := links.map fun L => L.value E refs vs with hV
      have hlook : ∀ (p : ℕ) (L : Link), links[p]? = some L → node V p = L.value E refs vs :=
        fun p L hp => by
          simp [hV, node, Array.getD_eq_getD_getElem?, hp]
      have hwf : GraphProof.wellFormed ops = true := by
        have := hck
        unfold treeOk at this
        dsimp only at this
        split at this
        · simp at this
        · simp only [Bool.and_eq_true] at this
          exact this.1.1.1
      have hR := run_of_near hwf (m3 V hlook)
      have hx0 : node V 0 = x := by rw [hlook 0 _ m2, Link.value, h0]
      have key := (treeOk_sound (Q := Q.joint ops) hck hR
        (by simp [hV, m1, Query.joint]) (by rw [hx0]; exact hx) rfl)
      intro c hc
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      have := key k (by simpa [Query.joint] using hk)
      simp only [Query.joint, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some] at this
      rw [hlook _ _ hl, Link.value, hout, hrout] at this
      obtain ⟨l1, l2⟩ := hlen _ hc
      rw [dotR, rowL_append] at this
      refine le_trans (le_of_eq ?_) this
      congr 1
      · refine rowL_congr _ _ _ fun t ht => ?_
        rw [Nat.zero_add, at0_append_left (by simp [hsz]; omega)]
        simp [Query.real]
      · refine rowL_congr _ _ _ fun t ht => ?_
        rw [at0_append_right (by simp [hsz, l1]), show 0 + Q.claims[k].a.length + t -
          (Array.map (fun v : ℤ => if true = true then (Q.so : ℝ) * ((v : ℝ) - Q.zo) else 0)
            (IntGraph.out Q.ops q)).size = 0 + t by simp [hsz, l1]]
        simp

/-- **If the check passes, every real input of the box meets every claim**, whatever its quantised
integers are, within the error allowed (`Quantised`): `a · u + b · y ≤ d`, with `u` the real numbers
that the outputs of the integer network stand for, and `y` the outputs of the original network over
the real numbers. -/
theorem sound {hs : List How} {tw : List (ℕ × ℕ)} {t : GraphProof.Tree}
    (h : check Q hs tw t = true) {x : Array ℝ} (hx : BoxA Q.lo Q.hi x) {q : Array ℤ}
    (hq : Quantised Q x q) :
    ∀ c ∈ Q.claims, dotR c.a (Q.real q) + dotR c.b (gEval Q.ref.toList x) ≤ c.d :=
  (check_run h hx hq).1.2

/-- **If the check passes, no accumulator and no 32-bit number of the integer network overflows**,
for the quantised integers of any real input of the box. -/
theorem check_fits {hs : List How} {tw : List (ℕ × ℕ)} {t : GraphProof.Tree}
    (h : check Q hs tw t = true) {x : Array ℝ} (hx : BoxA Q.lo Q.hi x) {q : Array ℤ}
    (hq : Quantised Q x q) :
    ∀ i < Q.ops.size, (Q.ops.getD i default).Fits (IntGraph.run Q.ops q) :=
  (check_run h hx hq).2

lemma rowL_unit (a : ℚ) (k : ℕ) (y : Array ℝ) : ∀ (n j : ℕ),
    rowL j ((List.range n).map fun t => if t = k then a else 0) y =
      if k < n then (a : ℝ) * at0 y (j + k) else 0
  | 0, j => by simp [rowL]
  | n + 1, j => by
    rw [List.range_succ, List.map_append, rowL_append, rowL_unit a k y n j]
    simp only [List.length_map, List.length_range, List.map_cons, List.map_nil, rowL, add_zero]
    rcases Nat.lt_trichotomy n k with h | h | h
    · simp [show ¬ k < n by omega, show ¬ n = k by omega, show ¬ k < n + 1 by omega]
    · subst h; simp
    · simp [h, show ¬ n = k by omega, show k < n + 1 by omega]

/-- **The gap**: with the claims `gapClaims g`, each output of the integer network, as a real
number, is within `g[k]` of that of the original at the same real input. -/
theorem near {hs : List How} {tw : List (ℕ × ℕ)} {t : GraphProof.Tree}
    (h : check Q hs tw t = true) {g : List ℚ} (hg : ∀ c ∈ gapClaims g, c ∈ Q.claims) {x : Array ℝ}
    (hx : BoxA Q.lo Q.hi x) {q : Array ℤ} (hq : Quantised Q x q) {k : ℕ} (hk : k < g.length) :
    |at0 (Q.real q) k - at0 (gEval Q.ref.toList x) k| ≤ (g.getD k 0 : ℚ) := by
  have hS := sound h hx hq
  have mem : ∀ c, c ∈ [(⟨unitList g.length k 1, unitList g.length k (-1), g.getD k 0⟩ : Claim),
      ⟨unitList g.length k (-1), unitList g.length k 1, g.getD k 0⟩] → c ∈ Q.claims := fun c hc =>
    hg c (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, hc⟩)
  have h1 := hS _ (mem _ (List.mem_cons_self ..))
  have h2 := hS _ (mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  simp only [dotR, unitList, rowL_unit, hk, ite_true, Nat.zero_add] at h1 h2
  push_cast at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- **The same class**: if the original gives output `c` more than output `k` by more than the sum
of their gaps, the integer network gives `c` more than `k`, in integers. -/
theorem lt_of_gap {hs : List How} {tw : List (ℕ × ℕ)} {t : GraphProof.Tree}
    (h : check Q hs tw t = true) (hso : 0 < Q.so) {g : List ℚ}
    (hg : ∀ c ∈ gapClaims g, c ∈ Q.claims) {x : Array ℝ} (hx : BoxA Q.lo Q.hi x) {q : Array ℤ}
    (hq : Quantised Q x q) {c k : ℕ} (hc : c < g.length) (hk : k < g.length)
    (hc' : c < Q.n) (hk' : k < Q.n)
    (hm : ((g.getD c 0 + g.getD k 0 : ℚ) : ℝ) <
      at0 (gEval Q.ref.toList x) c - at0 (gEval Q.ref.toList x) k) :
    at0 (IntGraph.out Q.ops q) k < at0 (IntGraph.out Q.ops q) c := by
  have a := abs_le.1 (near h hg hx hq hc)
  have b := abs_le.1 (near h hg hx hq hk)
  have hs := (check_run h hx hq).1.1
  rw [Query.real, at0_map, ite_eq_left (by omega)] at a b
  have hso' : (0 : ℝ) < Q.so := by exact_mod_cast hso
  push_cast at hm
  have : (Q.so : ℝ) * (at0 (IntGraph.out Q.ops q) k : ℤ) <
      Q.so * (at0 (IntGraph.out Q.ops q) c : ℤ) := by linarith [a.1, a.2, b.1, b.2]
  exact_mod_cast lt_of_mul_lt_mul_left this hso'.le

lemma rowL_add : ∀ (a b : List ℚ) (j : ℕ) (y : Array ℝ), a.length = b.length →
    rowL j (List.zipWith (· + ·) a b) y = rowL j a y + rowL j b y
  | [], [], _, _, _ => by simp [rowL]
  | c :: a, d :: b, j, y, h => by
    simp only [List.zipWith_cons_cons, rowL, rowL_add a b (j + 1) y (by simpa using h)]
    push_cast; ring

/-- **The same class, from a claim on the margin**: with `marginClaim n c k d` among the claims, if
the original gives output `c` more than output `k` by more than `d`, the integer network gives `c`
more than `k`, in integers. -/
theorem lt_of_margin {hs : List How} {tw : List (ℕ × ℕ)} {t : GraphProof.Tree}
    (h : check Q hs tw t = true) (hso : 0 < Q.so) {x : Array ℝ} (hx : BoxA Q.lo Q.hi x)
    {q : Array ℤ} (hq : Quantised Q x q) {c k : ℕ} {d : ℚ} (hc : c < Q.n) (hk : k < Q.n)
    (hcl : marginClaim Q.n c k d ∈ Q.claims)
    (hm : (d : ℝ) < at0 (gEval Q.ref.toList x) c - at0 (gEval Q.ref.toList x) k) :
    at0 (IntGraph.out Q.ops q) k < at0 (IntGraph.out Q.ops q) c := by
  have h1 := sound h hx hq _ hcl
  have hs := (check_run h hx hq).1.1
  simp only [marginClaim, dotR] at h1
  rw [rowL_add _ _ _ _ (by simp [unitList]), rowL_add _ _ _ _ (by simp [unitList])] at h1
  simp only [unitList, rowL_unit, hc, hk, ite_true, Nat.zero_add] at h1
  rw [Query.real, at0_map, at0_map, ite_eq_left (by omega), ite_eq_left (by omega)] at h1
  have hso' : (0 : ℝ) < Q.so := by exact_mod_cast hso
  push_cast at h1
  have : (Q.so : ℝ) * (at0 (IntGraph.out Q.ops q) k : ℤ) <
      Q.so * (at0 (IntGraph.out Q.ops q) c : ℤ) := by linarith
  exact_mod_cast lt_of_mul_lt_mul_left this hso'.le

end QuantGapGraph

end NeuralNet

end Englib
