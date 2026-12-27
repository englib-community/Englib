/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Graph
public import Englib.Core.NeuralNet.IntGraph.Defs
public import Englib.Core.NeuralNet.Requant
public import Englib.Core.Parallel

/-!
# Integer networks as graphs of operations, and proofs of their properties

A network deployed on a microcontroller or a phone usually runs in 8-bit integers: convolutions,
depthwise convolutions and dense layers add products in a 32-bit accumulator, a requantisation
brings each sum back to 8 bits with a scale per channel, residual connections add two tensors after
rescaling them, and activations such as ReLU and ReLU6 are clamps. All of it is integer arithmetic:
given the integers of the network and the rounding rule of the runtime (`Requant.Law`), the output
is an exact function of the input, `IntGraph.out`.

This module proves properties of that function for every integer input of a box: no rounding of a
floating-point original is involved, and nothing is estimated.

**The method.** The boxes of the nodes come first, by going forward (`IOp.step`), where every
accumulator and every 32-bit number is shown to stay in its range. Then a linear form in the output
is carried back, operation by operation, to the input (`goBack`), and stays a lower bound:
- an affine map gives its rows, a sum passes its coefficients to both terms;
- a requantisation moves a value by at most `Law.err`, about half a unit of the output: it is a
  line with that error (`requantLine_le`);
- a clamp is piecewise linear, like a ReLU: over an interval it lies above `d x + k` for **any**
  slope `d` and the best constant `k` (`clampLine_le`);
- a maximum with a coefficient at least 0 is at least one of its entries; with one below 0 it lies
  below a line.
A tree of cases narrows the boxes: by a split on an entry of a node (at most `v`, or at least
`v + 1`, as the entries are integers), and by `ranges`, which bounds the entries that matter by the
same method. As the outputs are integers, a claim `c · y ≤ d` can only fail by a whole unit: a lower
bound of `d − c · y` above `−1` proves it.

## Main definitions

* `IntGraph.IOp`, `IntGraph.IOp.eval`, `IntGraph.out`: the operations, their values, the output of
  a network.
* `IntGraph.IOp.Fits`: every 32-bit number of an operation is in range, in any order of the sums.
* `IntGraph.Query`, `IntGraph.check`: a claim on the outputs over a box, and the check of a proof.
* `IntGraph.Window.convRow`: a convolution as sparse rows.

## Main statements

* `IntGraph.goBack_le`: **going back gives a lower bound**, whatever the slopes.
* `IntGraph.sound`: **if the check passes, the outputs for every integer input of the box satisfy
  the claim**.
* `IntGraph.check_fits`: **if the check passes, no accumulator and no 32-bit number overflows**.
* `IntGraph.convRow_sum`: a sparse row of `Window.convRow` gives the sum that defines a
  convolution, with the padding at the zero point.

## Implementation notes

The checker works in integers only, with coefficients in units of `2^(−64)`: the weights are
integers, so an affine map back is exact. The laws that state a real factor (ONNX) use fractions
for the two ends of each interval.

Not modelled: softmax and other functions of a table; a runtime whose kernels do not follow the
law named. The gap between the integer network and the floating-point one it comes from is another
question.

## References

* B. Jacob et al., "Quantization and Training of Neural Networks for Efficient
  Integer-Arithmetic-Only Inference", CVPR 2018, <https://arxiv.org/abs/1712.05877>
* H. Zhang et al., "Efficient Neural Network Robustness Certification with General Activation
  Functions", NeurIPS 2018, <https://arxiv.org/abs/1811.00866>
* S. Wang et al., "Beta-CROWN: Efficient Bound Propagation with Per-neuron Split Constraints for
  Neural Network Robustness Verification", NeurIPS 2021, <https://arxiv.org/abs/2103.06624>

## Tags

neural network, quantisation, int8, convolution, integer arithmetic, bound propagation

## Summary

- Contents: integer networks as graphs (convolutions, residual additions, pooling, clamps) with the
  requantisation rule of a named runtime, and claims on their outputs over a box of inputs
- Results: **a passing check proves the claims for every integer input of the box**, and that no
  accumulator overflows
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace IntGraph

open Requant (Law isInt32 int32Min int32Max)
open Finset

/-! ### Linear forms -/

/-- `Σ_j A_j x_j`. -/
def rowV (A x : Array ℤ) : ℤ := ∑ j ∈ range A.size, at0 A j * at0 x j

/-- **The value of a linear form** in the entries of the nodes. -/
def tabV (T : Table) (vs : Array (Array ℤ)) : ℤ :=
  ∑ i ∈ range T.size, rowV (T.getD i #[]) (val vs i)

lemma at0_out {x : Array ℤ} {j : ℕ} (h : x.size ≤ j) : at0 x j = 0 := by
  rw [at0_eq, dite_eq_right_of_eq_false (eq_false (by omega))]

lemma rowV_eq {A x : Array ℤ} {n : ℕ} (h : A.size ≤ n ∨ x.size ≤ n) :
    rowV A x = ∑ j ∈ range n, at0 A j * at0 x j := by
  unfold rowV
  rcases le_total A.size n with hn | hn
  · refine sum_subset (range_mono hn) fun j _ hj => ?_
    rw [at0_out (x := A) (by simpa using hj), zero_mul]
  · refine (sum_subset (range_mono hn) fun j hj hj' => ?_).symm
    simp only [mem_range, not_lt] at hj hj'
    rw [at0_out (x := x) (by omega), mul_zero]

lemma rowV_empty (x : Array ℤ) : rowV #[] x = 0 := by simp [rowV]

lemma at0_zeros (n j : ℕ) : at0 (Array.replicate n (0 : ℤ)) j = 0 := by
  rw [at0_eq]; split_ifs <;> simp

lemma rowV_zeros (n : ℕ) (x : Array ℤ) : rowV (Array.replicate n 0) x = 0 :=
  sum_eq_zero fun j _ => by rw [at0_zeros, zero_mul]

lemma at0_modify (x : Array ℤ) (j k : ℕ) (f : ℤ → ℤ) :
    at0 (x.modify j f) k = if k = j ∧ j < x.size then f (at0 x j) else at0 x k := by
  rw [at0_eq, at0_eq x j, at0_eq x k]
  simp only [Array.size_modify, Array.getElem_modify]
  by_cases hk : k = j
  · subst hk; by_cases h : k < x.size <;> simp [h]
  · have : ¬ j = k := fun h => hk h.symm
    simp [hk, this]

lemma sum_bump {n j : ℕ} (hj : j < n) (f : ℕ → ℤ) (v : ℤ) :
    ∑ k ∈ range n, (f k + if k = j then v else 0) = ∑ k ∈ range n, f k + v := by
  rw [sum_add_distrib, sum_ite_eq' (range n) j, ite_eq_left (by simpa)]

lemma rowV_modify {A x : Array ℤ} (h : x.size ≤ A.size) (j : ℕ) (v : ℤ) :
    rowV (A.modify j (· + v)) x = rowV A x + v * at0 x j := by
  unfold rowV
  rw [Array.size_modify]
  by_cases hj : j < A.size
  · rw [← sum_bump hj]
    refine sum_congr rfl fun k _ => ?_
    rw [at0_modify]
    by_cases hk : k = j
    · subst hk; simp [hj, add_mul]
    · simp [hk]
  · rw [at0_out (x := x) (by omega), mul_zero, add_zero]
    refine sum_congr rfl fun k _ => ?_
    rw [at0_modify]; simp [hj]

lemma rowV_addArr (A B x : Array ℤ) : rowV (addArr A B) x = rowV A x + rowV B x := by
  by_cases hA : A.isEmpty
  · rw [addArr, ite_eq_left hA, Array.isEmpty_iff.1 hA, rowV_empty, zero_add]
  rw [rowV_eq (.inl (le_max_left A.size B.size)), rowV_eq (.inl (le_max_right A.size B.size)),
    rowV, ← sum_add_distrib]
  have hs : (addArr A B).size = max A.size B.size := by simp [addArr, hA]
  rw [hs]
  refine sum_congr rfl fun j hj => ?_
  rw [addArr, ite_eq_right hA, at0_rangeMap, ite_eq_left (mem_range.1 hj)]
  ring

lemma getD_addTo (T : Table) (s : ℕ) (v : Array ℤ) (k : ℕ) :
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

lemma addTo_size (T : Table) (s : ℕ) (v : Array ℤ) : (addTo T s v).size = T.size := by
  simp [addTo]

lemma tabV_addTo {T : Table} {s : ℕ} (hs : s < T.size) (v : Array ℤ) (vs : Array (Array ℤ)) :
    tabV (addTo T s v) vs = tabV T vs + rowV v (val vs s) := by
  unfold tabV
  rw [addTo_size, ← sum_bump hs]
  refine sum_congr rfl fun k _ => ?_
  rw [getD_addTo]
  by_cases h : k = s
  · subst h; simp [hs, rowV_addArr]
  · simp [h]

lemma getD_clear (T : Table) (i k : ℕ) :
    (T.setIfInBounds i #[]).getD k #[] = if k = i then #[] else T.getD k #[] := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : i = k
  · subst h
    by_cases hi : i < T.size <;> simp [hi]
  · have : ¬ k = i := fun h' => h h'.symm
    simp [h, this]

lemma tabV_clear (T : Table) (i : ℕ) (vs : Array (Array ℤ)) :
    tabV T vs = tabV (T.setIfInBounds i #[]) vs + rowV (T.getD i #[]) (val vs i) := by
  unfold tabV
  rw [Array.size_setIfInBounds]
  by_cases hi : i < T.size
  · rw [← sum_bump hi]
    refine sum_congr rfl fun k _ => ?_
    rw [getD_clear]
    by_cases h : k = i
    · subst h; simp [rowV_empty]
    · simp [h]
  · have : T.getD i #[] = #[] := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega : T.size ≤ i)]
    rw [this, rowV_empty, add_zero]
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.1 hk
    rw [getD_clear, ite_eq_right (by omega)]

/-- `Σ_t A_t x_(j + t)` over a list. -/
def rowL : ℕ → List ℤ → Array ℤ → ℤ
  | _, [], _ => 0
  | j, A :: As, x => A * at0 x j + rowL (j + 1) As x

lemma rowL_eq : ∀ (As : List ℤ) (j : ℕ) (x : Array ℤ),
    rowL j As x = ∑ t ∈ range As.length, As.getD t 0 * at0 x (j + t)
  | [], _, _ => by simp [rowL]
  | A :: As, j, x => by
    rw [rowL, rowL_eq As, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun t _ => by rw [show j + 1 + t = j + (t + 1) by ring]

lemma at0_toList (A : Array ℤ) (t : ℕ) : A.toList.getD t 0 = at0 A t := by
  simp [at0, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

lemma rowL_toList (A x : Array ℤ) : rowL 0 A.toList x = rowV A x := by
  rw [rowL_eq, rowV, Array.length_toList]
  exact sum_congr rfl fun t _ => by rw [Nat.zero_add, at0_toList]

/-! ### Boxes -/

/-- **A vector of integers in a box**: as many entries as it, each between its two ends. -/
def BoxI (lu : Box) (x : Array ℤ) : Prop :=
  lu.1.size = x.size ∧ lu.2.size = x.size ∧ ∀ j, at0 lu.1 j ≤ at0 x j ∧ at0 x j ≤ at0 lu.2 j

/-- Every node lies in its box. -/
def Inv (bs : Boxes) (vs : Array (Array ℤ)) : Prop := ∀ i, BoxI (boxOf bs i) (val vs i)

/-- `Σ |w (x_j − z)|` over a sparse row. -/
def absSum (z : ℤ) (x : Array ℤ) (row : Array (ℕ × ℤ)) : ℤ :=
  (row.toList.map fun p => |p.2 * (at0 x p.1 - z)|).sum

/-- **Every 32-bit number of an operation is in range**, for the vectors `vs` of the nodes: the bias
and the terms of an accumulator have magnitudes that sum to at most `2^(bits − 1) − 1`, so that no
partial sum overflows, in any order; a sum of two entries is at most that in magnitude; the steps of
a requantisation (`Law.fits`) and its result are 32-bit integers. -/
def IOp.Fits (vs : Array (Array ℤ)) : IOp → Prop
  | .lin s z rows b bits => bits = 0 ∨ ∀ i < rows.size,
      |at0 b i| + absSum z (val vs s) (rows.getD i #[]) ≤ cap bits
  | .add a b bits => bits = 0 ∨ ∀ j, |at0 (val vs a) j + at0 (val vs b) j| ≤ cap bits
  | .requant s laws z => ∀ j < laws.size, (laws.getD j default).fits (at0 (val vs s) j) = true ∧
      isInt32 (z + (laws.getD j default).run (at0 (val vs s) j)) = true
  | .pool _ _ | .clamp _ _ _ => True

/-- What an operation needs for its bounds. -/
def IOp.Ok (vs : Array (Array ℤ)) : IOp → Prop
  | .lin _ _ _ _ _ => True
  | .add a b _ => (val vs a).size = (val vs b).size
  | .pool _ groups => ∀ g ∈ groups, 0 < g.size
  | .requant s laws _ => laws.size = (val vs s).size ∧ ∀ L ∈ laws, L.valid = true
  | .clamp _ lo hi => lo ≤ hi

lemma lowAt_le {c l u x : ℤ} (h1 : l ≤ x) (h2 : x ≤ u) : lowAt c l u ≤ c * x := by
  unfold lowAt
  rcases le_total 0 c with hc | hc
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left h1 hc)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left h2 hc)

lemma mul_mem {w a l u x : ℤ} (h1 : l ≤ x) (h2 : x ≤ u) :
    min (w * (l - a)) (w * (u - a)) ≤ w * (x - a) ∧
      w * (x - a) ≤ max (w * (l - a)) (w * (u - a)) := by
  refine ⟨lowAt_le (by omega) (by omega), ?_⟩
  have := lowAt_le (c := -w) (l := l - a) (u := u - a) (x := x - a) (by omega) (by omega)
  unfold lowAt at this
  rw [neg_mul, neg_mul, neg_mul, min_neg_neg] at this
  omega

lemma rowBounds_spec {l u x : Array ℤ} (hx : ∀ j, at0 l j ≤ at0 x j ∧ at0 x j ≤ at0 u j) (z : ℤ)
    (row : Array (ℕ × ℤ)) :
    (rowBounds z l u row).1 ≤ rowSum z x row ∧ rowSum z x row ≤ (rowBounds z l u row).2.1 ∧
      absSum z x row ≤ (rowBounds z l u row).2.2 := by
  unfold rowBounds rowSum absSum
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  generalize row.toList = ps
  suffices H : ∀ (ps : List (ℕ × ℤ)) (s : ℤ × ℤ × ℤ) (r m : ℤ), s.1 ≤ r → r ≤ s.2.1 →
      m ≤ s.2.2 →
      (ps.foldl (fun s p =>
        let a := p.2 * (at0 l p.1 - z)
        let b := p.2 * (at0 u p.1 - z)
        (s.1 + min a b, s.2.1 + max a b, s.2.2 + max (a.natAbs : Int) (b.natAbs : Int))) s).1 ≤
        ps.foldl (fun s p => s + p.2 * (at0 x p.1 - z)) r ∧
      ps.foldl (fun s p => s + p.2 * (at0 x p.1 - z)) r ≤ (ps.foldl (fun s p =>
        let a := p.2 * (at0 l p.1 - z)
        let b := p.2 * (at0 u p.1 - z)
        (s.1 + min a b, s.2.1 + max a b, s.2.2 + max (a.natAbs : Int) (b.natAbs : Int))) s).2.1 ∧
      m + (ps.map fun p => |p.2 * (at0 x p.1 - z)|).sum ≤ (ps.foldl (fun s p =>
        let a := p.2 * (at0 l p.1 - z)
        let b := p.2 * (at0 u p.1 - z)
        (s.1 + min a b, s.2.1 + max a b,
          s.2.2 + max (a.natAbs : Int) (b.natAbs : Int))) s).2.2 by
    simpa using H ps (0, 0, 0) 0 0 le_rfl le_rfl le_rfl
  intro ps
  induction ps with
  | nil => intro s r m h1 h2 h3; simpa using ⟨h1, h2, h3⟩
  | cons p ps ih =>
    intro s r m h1 h2 h3
    obtain ⟨k1, k2⟩ := mul_mem (w := p.2) (a := z) (hx p.1).1 (hx p.1).2
    have k3 : |p.2 * (at0 x p.1 - z)| ≤ max ((p.2 * (at0 l p.1 - z)).natAbs : ℤ)
        ((p.2 * (at0 u p.1 - z)).natAbs : ℤ) := by rw [abs_le]; omega
    have := ih (s.1 + min (p.2 * (at0 l p.1 - z)) (p.2 * (at0 u p.1 - z)),
      s.2.1 + max (p.2 * (at0 l p.1 - z)) (p.2 * (at0 u p.1 - z)),
      s.2.2 + max ((p.2 * (at0 l p.1 - z)).natAbs : ℤ) ((p.2 * (at0 u p.1 - z)).natAbs : ℤ))
      (r + p.2 * (at0 x p.1 - z)) (m + |p.2 * (at0 x p.1 - z)|) (by dsimp only; omega)
      (by dsimp only; omega) (by dsimp only; omega)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [← add_assoc]
    exact this

lemma foldl_max_le {x : Array ℤ} {t : ℤ} : ∀ (js : List ℕ) (m : ℤ), m ≤ t →
    (∀ j ∈ js, at0 x j ≤ t) → js.foldl (fun m k => max m (at0 x k)) m ≤ t
  | [], _, h, _ => h
  | j :: js, m, h, h' => foldl_max_le js _ (max_le h (h' j (by simp)))
      fun k hk => h' k (by simp [hk])

lemma le_foldl_max (x : Array ℤ) : ∀ (js : List ℕ) (m : ℤ),
    m ≤ js.foldl (fun m k => max m (at0 x k)) m ∧
      ∀ j ∈ js, at0 x j ≤ js.foldl (fun m k => max m (at0 x k)) m
  | [], m => by simp
  | j :: js, m => by
    obtain ⟨h1, h2⟩ := le_foldl_max x js (max m (at0 x j))
    refine ⟨(le_max_left _ _).trans h1, fun k hk => ?_⟩
    rcases List.mem_cons.1 hk with rfl | hk
    · exact (le_max_right _ _).trans h1
    · exact h2 k hk

lemma le_gmaxI (x : Array ℤ) {g : Array ℕ} {j : ℕ} (hj : j ∈ g) : at0 x j ≤ gmaxI x g := by
  have hj' : j ∈ g.toList := by simpa using hj
  unfold gmaxI
  cases hg : g.toList with
  | nil => simp [hg] at hj'
  | cons a as =>
    rw [hg] at hj'
    rcases List.mem_cons.1 hj' with rfl | h
    · exact (le_foldl_max x as _).1
    · exact (le_foldl_max x as _).2 j h

lemma gmaxI_le {x : Array ℤ} {g : Array ℕ} (hg : 0 < g.size) {t : ℤ}
    (h : ∀ j ∈ g, at0 x j ≤ t) : gmaxI x g ≤ t := by
  have h' : ∀ j ∈ g.toList, at0 x j ≤ t := fun j hj => h j (by simpa using hj)
  unfold gmaxI
  cases hl : g.toList with
  | nil => simp [← Array.length_toList, hl] at hg
  | cons a as =>
    rw [hl] at h'
    exact foldl_max_le as _ (h' a (by simp)) fun j hj => h' j (by simp [hj])

lemma gmaxI_mem (x : Array ℤ) {g : Array ℕ} (hg : 0 < g.size) : ∃ j ∈ g, gmaxI x g = at0 x j := by
  by_contra hc
  push Not at hc
  have h : ∀ j ∈ g, at0 x j ≤ gmaxI x g - 1 := fun j hj => by
    have h1 := le_gmaxI x hj
    have h2 := hc j hj
    omega
  have := gmaxI_le hg h
  omega

lemma gmaxI_mono {x y : Array ℤ} (h : ∀ j, at0 x j ≤ at0 y j) {g : Array ℕ} (hg : 0 < g.size) :
    gmaxI x g ≤ gmaxI y g :=
  gmaxI_le hg fun j hj => (h j).trans (le_gmaxI y hj)

lemma clampI_mono (lo hi : ℤ) {x y : ℤ} (h : x ≤ y) : clampI lo hi x ≤ clampI lo hi y := by
  unfold clampI; omega

lemma isInt32_mid {a b x : ℤ} (h1 : a ≤ x) (h2 : x ≤ b) (ha : isInt32 a = true)
    (hb : isInt32 b = true) : isInt32 x = true := by
  simp only [isInt32, Bool.and_eq_true, decide_eq_true_eq] at *
  omega

/-- Between two accumulators that fit, all fit. -/
lemma fits_mid {L : Law} (hv : L.valid = true) {a b x : ℤ} (h1 : a ≤ x) (h2 : x ≤ b)
    (ha : L.fits a = true) (hb : L.fits b = true) : L.fits x = true := by
  simp only [Law.fits, Bool.and_eq_true] at ha hb ⊢
  refine ⟨isInt32_mid (Law.run_mono hv h1) (Law.run_mono hv h2) ha.1 hb.1, ?_⟩
  have ha := ha.2
  have hb := hb.2
  have sh : ∀ s : ℤ, a * 2 ^ Requant.left s ≤ x * 2 ^ Requant.left s ∧
      x * 2 ^ Requant.left s ≤ b * 2 ^ Requant.left s := fun s =>
    ⟨mul_le_mul_of_nonneg_right h1 (by positivity), mul_le_mul_of_nonneg_right h2 (by positivity)⟩
  cases L with
  | onnxQLinear10 m => rfl
  | ortFloat32v1_20 m | xnnpackFloat32v2_18 m => exact isInt32_mid h1 h2 ha hb
  | litertSingle2_18 M s => exact isInt32_mid h1 h2 ha hb
  | litertDouble2_18 M s =>
    simp only [Bool.and_eq_true] at ha hb ⊢
    exact ⟨isInt32_mid h1 h2 ha.1 hb.1, isInt32_mid (sh s).1 (sh s).2 ha.2 hb.2⟩
  | cmsisDouble7_0 M s =>
    simp only [Bool.and_eq_true] at ha hb ⊢
    exact ⟨isInt32_mid h1 h2 ha.1 hb.1, isInt32_mid (sh s).1 (sh s).2 ha.2 hb.2⟩
  | cmsisSingle7_0 M s =>
    have hM := (Requant.fixed_valid hv).1
    have q1 : a * M / 2 ^ (Requant.total s - 1) ≤ x * M / 2 ^ (Requant.total s - 1) :=
      Int.ediv_le_ediv (by positivity) (mul_le_mul_of_nonneg_right h1 hM)
    have q2 : x * M / 2 ^ (Requant.total s - 1) ≤ b * M / 2 ^ (Requant.total s - 1) :=
      Int.ediv_le_ediv (by positivity) (mul_le_mul_of_nonneg_right h2 hM)
    simp only [Bool.and_eq_true] at ha hb ⊢
    exact ⟨isInt32_mid h1 h2 ha.1 hb.1, isInt32_mid q1 q2 ha.2.1 hb.2.1,
      isInt32_mid (by omega) (by omega) ha.2.2 hb.2.2⟩
  | litertAverage2_18 n =>
    simp only [Bool.and_eq_true] at ha hb ⊢
    exact ⟨isInt32_mid h1 h2 ha.1 hb.1, isInt32_mid (by omega) (by omega) ha.2.1 hb.2.1,
      isInt32_mid (by omega) (by omega) ha.2.2 hb.2.2⟩

lemma getD_mem {α : Type} [Inhabited α] {a : Array α} {j : ℕ} (hj : j < a.size) :
    a.getD j default = a[j] := by
  simp [Array.getD_eq_getD_getElem?, hj]

/-- **One operation forward**: if it meets its conditions on the boxes, its output lies in the box
computed, and none of its 32-bit numbers overflows. -/
theorem step_mem {bs : Boxes} {vs : Array (Array ℤ)} (hB : Inv bs vs) (op : IOp) {b : Box}
    (h : op.step bs = some b) : BoxI b (op.eval vs) ∧ op.Ok vs ∧ op.Fits vs := by
  cases op with
  | lin s z rows b bits =>
    simp only [IOp.step] at h
    split_ifs at h with hc
    obtain ⟨hs, hc⟩ := hc
    obtain rfl := Option.some.inj h
    obtain ⟨x1, x2, x3⟩ := hB s
    have hr := fun row => rowBounds_spec (z := z) x3 row
    refine ⟨⟨by simp [IOp.eval], by simp [IOp.eval], fun j => ?_⟩, trivial, ?_⟩
    · simp only [IOp.eval]
      rw [at0_map', at0_map', at0_zipWith]
      by_cases hj : j < rows.size ∧ j < b.size
      · have hj' : j < min rows.size b.size := by omega
        simp only [Array.size_zipWith, hj, hj', and_self, dite_true, Array.getElem_zipWith]
        have := hr rows[j]
        constructor <;> omega
      · have hj' : ¬ j < min rows.size b.size := by omega
        simp [hj, hj']
    · rcases hc with hc | hc
      · exact .inl hc
      · refine .inr fun i hi => ?_
        rw [Array.all_eq_true] at hc
        simp only [Array.size_zipWith, Array.getElem_zipWith, decide_eq_true_eq] at hc
        have := hc i (by omega)
        have h2 := hr rows[i]
        have e1 : at0 b i = b[i] := by rw [at0_eq]; simp [hs ▸ hi]
        have e2 : rows.getD i #[] = rows[i] := by simp [Array.getD_eq_getD_getElem?, hi]
        rw [e1, e2, ← Int.natCast_natAbs]
        omega
  | add a b bits =>
    simp only [IOp.step] at h
    split_ifs at h with hc
    obtain ⟨hs, hc⟩ := hc
    obtain rfl := Option.some.inj h
    obtain ⟨x1, x2, x3⟩ := hB a
    obtain ⟨y1, y2, y3⟩ := hB b
    have hbox : ∀ j, at0 (Array.zipWith (· + ·) (boxOf bs a).1 (boxOf bs b).1) j ≤
        at0 (val vs a) j + at0 (val vs b) j ∧ at0 (val vs a) j + at0 (val vs b) j ≤
        at0 (Array.zipWith (· + ·) (boxOf bs a).2 (boxOf bs b).2) j := fun j => by
      have := x3 j
      have := y3 j
      rw [at0_zipWith', at0_zipWith']
      split_ifs with h1 h2 h2
      · omega
      · omega
      · omega
      · rw [at0_out (x := val vs a) (by omega), at0_out (x := val vs b) (by omega)]; simp
    refine ⟨⟨by simp [IOp.eval, x1, y1], by simp [IOp.eval, x2, y2], fun j => ?_⟩, ?_, ?_⟩
    · have := hbox j
      simp only [IOp.eval]
      rw [at0_zipWith' _ (val vs a)]
      split_ifs with h1
      · exact this
      · rw [at0_out (x := val vs a) (by omega), at0_out (x := val vs b) (by omega)] at this
        simpa using this
    · simp only [IOp.Ok]; omega
    · rcases hc with hc | hc
      · exact .inl hc
      · refine .inr fun j => ?_
        have := hbox j
        simp only [Bool.and_eq_true, Array.all_eq_true, decide_eq_true_eq] at hc
        by_cases hj : j < (val vs a).size
        · have h1 := hc.1 j (by simp only [Array.size_zipWith]; omega)
          have h2 := hc.2 j (by simp only [Array.size_zipWith]; omega)
          rw [at0_eq (Array.zipWith _ (boxOf bs a).1 _),
            at0_eq (Array.zipWith _ (boxOf bs a).2 _),
            dite_eq_left_of_eq_true (eq_true (by simp only [Array.size_zipWith]; omega)),
            dite_eq_left_of_eq_true (eq_true (by simp only [Array.size_zipWith]; omega))] at this
          rw [abs_le]; omega
        · rw [at0_out (x := val vs a) (by omega), at0_out (x := val vs b) (by omega)]
          have : 0 ≤ cap bits := by
            unfold cap; have : (1 : ℤ) ≤ 2 ^ (bits - 1) := one_le_pow₀ (by norm_num); omega
          simpa using this
  | pool s groups =>
    simp only [IOp.step] at h
    split_ifs at h with hc
    obtain rfl := Option.some.inj h
    obtain ⟨x1, x2, x3⟩ := hB s
    have hg : ∀ g ∈ groups, 0 < g.size := by
      intro g hg
      have := (Array.all_eq_true_iff_forall_mem.1 hc) g hg
      simpa using this
    refine ⟨⟨by simp [IOp.eval], by simp [IOp.eval], fun j => ?_⟩, hg, trivial⟩
    simp only [IOp.eval]
    rw [at0_map', at0_map', at0_map']
    split_ifs with hj
    · have := hg _ (Array.getElem_mem hj)
      exact ⟨gmaxI_mono (fun j => (x3 j).1) this, gmaxI_mono (fun j => (x3 j).2) this⟩
    · exact ⟨le_rfl, le_rfl⟩
  | requant s laws z =>
    simp only [IOp.step] at h
    split_ifs at h with hc
    obtain ⟨hs, hv, hf1, hf2, h32l, h32u⟩ := hc
    obtain rfl := Option.some.inj h
    obtain ⟨x1, x2, x3⟩ := hB s
    have hv' : ∀ L ∈ laws, L.valid = true := fun L hL =>
      (Array.all_eq_true_iff_forall_mem.1 hv) L hL
    rw [Array.all_eq_true] at hf1 hf2 h32l h32u
    simp only [Array.size_zipWith, Array.getElem_zipWith, id_eq] at hf1 hf2 h32l h32u
    have hx : ∀ j (h1 : j < (boxOf bs s).1.size) (h2 : j < (boxOf bs s).2.size),
        (boxOf bs s).1[j] ≤ at0 (val vs s) j ∧ at0 (val vs s) j ≤ (boxOf bs s).2[j] := by
      intro j h1 h2
      have := x3 j
      rwa [at0_eq (boxOf bs s).1, at0_eq (boxOf bs s).2, dite_eq_left_of_eq_true (eq_true h1),
        dite_eq_left_of_eq_true (eq_true h2)] at this
    refine ⟨⟨by simp [IOp.eval, x1], by simp [IOp.eval, x2], fun j => ?_⟩,
      ⟨by omega, hv'⟩, fun j hj => ?_⟩
    · simp only [IOp.eval]
      rw [at0_zipWith, at0_zipWith, at0_zipWith]
      by_cases hj : j < laws.size
      · have e : (val vs s)[j]'(by omega) = at0 (val vs s) j := by
          rw [at0_eq, dite_eq_left_of_eq_true (eq_true (by omega))]
        have hxj := hx j (by omega) (by omega)
        have hL := hv' _ (Array.getElem_mem hj)
        rw [dite_eq_left_of_eq_true (eq_true ⟨hj, by omega⟩),
          dite_eq_left_of_eq_true (eq_true ⟨hj, by omega⟩),
          dite_eq_left_of_eq_true (eq_true ⟨hj, by omega⟩), e]
        have := Law.run_mono hL hxj.1
        have := Law.run_mono hL hxj.2
        constructor <;> omega
      · simp [hj]
    · have hxj := hx j (by omega) (by omega)
      have hL := hv' _ (Array.getElem_mem hj)
      rw [getD_mem hj]
      have r1 := Law.run_mono hL hxj.1
      have r2 := Law.run_mono hL hxj.2
      exact ⟨fits_mid hL hxj.1 hxj.2 (hf1 j (by omega)) (hf2 j (by omega)),
        isInt32_mid (by omega) (by omega) (h32l j (by omega)) (h32u j (by omega))⟩
  | clamp s lo hi =>
    simp only [IOp.step] at h
    split_ifs at h with hc
    obtain rfl := Option.some.inj h
    obtain ⟨x1, x2, x3⟩ := hB s
    refine ⟨⟨by simp [IOp.eval, x1], by simp [IOp.eval, x2], fun j => ?_⟩, hc, trivial⟩
    simp only [IOp.eval]
    rw [at0_map, at0_map, at0_map, x1, x2]
    split_ifs with hj
    · exact ⟨clampI_mono _ _ (x3 j).1, clampI_mono _ _ (x3 j).2⟩
    · exact ⟨le_rfl, le_rfl⟩

/-! ### One operation back -/

/-- **A requantisation is a line with an error**: for every slope, the constant of `requantLine`
gives a lower bound of `a (z + L(x))` over the interval. -/
theorem requantLine_le {L : Law} (hv : L.valid = true) (z : ℤ) {l u x : ℤ} (h1 : l ≤ x)
    (h2 : x ≤ u) (a : ℤ) (hint : Option ℤ) :
    (requantLine L z l u a hint).1 * x + (requantLine L z l u a hint).2 ≤ a * (z + L.run x) := by
  unfold requantLine
  dsimp only
  split_ifs with hc
  · have r1 := Law.run_mono hv h1
    have r2 := Law.run_mono hv h2
    rw [show L.run x = L.run l by omega]; simp
  · have hq : (0 : ℤ) < (L.slope.2 : ℤ) := by exact_mod_cast Law.slope_pos hv
    generalize hint.getD (a * L.slope.1 / (L.slope.2 : ℤ)) = d
    have hB : |x| ≤ max (l.natAbs : ℤ) (u.natAbs : ℤ) := by rw [abs_le]; omega
    have hn := Law.near hv hB
    generalize L.err (max (l.natAbs : ℤ) (u.natAbs : ℤ)) = e at *
    generalize (L.slope.2 : ℤ) = q at *
    generalize L.slope.1 = p at *
    generalize L.run x = r at *
    have hl := lowAt_le (c := a * p - d * q) h1 h2
    have he : -((a.natAbs : ℤ) * e) ≤ a * (q * r - p * x) := by
      have h3 : |a * (q * r - p * x)| ≤ (a.natAbs : ℤ) * e := by
        rw [abs_mul, Int.natCast_natAbs]
        exact mul_le_mul_of_nonneg_left hn (abs_nonneg a)
      exact (abs_le.1 h3).1
    have key : (lowAt (a * p - d * q) l u - (a.natAbs : ℤ) * e) / q ≤ a * r - d * x := by
      refine Int.ediv_le_of_le_mul hq ?_
      have e1 : (a * r - d * x) * q = a * (q * r - p * x) + (a * p - d * q) * x := by ring
      rw [e1]; linarith
    linarith [mul_add a z r]

/-- **A clamp lies above its line**, for every slope: over `[l, u]`, `a · clamp(x) ≥ d x + k` with
the constant of `clampLine`. -/
theorem clampLine_le {lo hi : ℤ} (hc : lo ≤ hi) {l u x : ℤ} (h1 : l ≤ x) (h2 : x ≤ u) (a : ℤ)
    (hint : Option ℤ) :
    (clampLine lo hi l u a hint).1 * x + (clampLine lo hi l u a hint).2 ≤ a * clampI lo hi x := by
  unfold clampLine
  dsimp only
  split_ifs with c0 c1 c2 c3
  · rw [show x = l by omega]; simp
  · rw [show clampI lo hi x = x by unfold clampI; omega]; simp
  · rw [show clampI lo hi x = lo by unfold clampI; omega]; simp
  · rw [show clampI lo hi x = hi by unfold clampI; omega]; simp
  · dsimp only
    generalize hint.getD (clampSlope lo hi l u a) = d
    set p := max l (min u lo) with hp
    set q := max l (min u hi) with hq
    set m := min (min (a * clampI lo hi l - d * l) (a * clampI lo hi u - d * u))
      (min (a * clampI lo hi p - d * p) (a * clampI lo hi q - d * q)) with hm
    have m1 : m ≤ a * clampI lo hi l - d * l := by omega
    have m2 : m ≤ a * clampI lo hi u - d * u := by omega
    have m3 : m ≤ a * clampI lo hi p - d * p := by omega
    have m4 : m ≤ a * clampI lo hi q - d * q := by omega
    clear_value m
    suffices m ≤ a * clampI lo hi x - d * x by omega
    -- linear between two points where the bound holds
    have flat : ∀ {s t y : ℤ}, s ≤ x → x ≤ t → m ≤ a * y - d * s → m ≤ a * y - d * t →
        m ≤ a * y - d * x := fun {s t y} hs ht k1 k2 => by
      have := lowAt_le (c := -d) hs ht
      unfold lowAt at this
      simp only [neg_mul] at this
      omega
    have mid : ∀ {s t : ℤ}, s ≤ x → x ≤ t → m ≤ a * s - d * s → m ≤ a * t - d * t →
        m ≤ a * x - d * x := fun {s t} hs ht k1 k2 => by
      have := lowAt_le (c := a - d) hs ht
      unfold lowAt at this
      simp only [sub_mul] at this
      omega
    rcases le_total x lo with hx | hx
    · -- the lower limit
      have e : ∀ t, t ≤ lo → clampI lo hi t = lo := fun t ht => by unfold clampI; omega
      rw [e x hx]
      rw [e l (by omega)] at m1
      rw [e p (by omega)] at m3
      exact flat h1 (by omega) m1 m3
    rcases le_total x hi with hx' | hx'
    · have e : ∀ t, lo ≤ t → t ≤ hi → clampI lo hi t = t := fun t ht ht' => by
        unfold clampI; omega
      rw [e x hx hx']
      rw [e p (by omega) (by omega)] at m3
      rw [e q (by omega) (by omega)] at m4
      exact mid (by omega) (by omega) m3 m4
    · have e : ∀ t, hi ≤ t → clampI lo hi t = hi := fun t ht => by unfold clampI; omega
      rw [e x hx']
      rw [e u (by omega)] at m2
      rw [e q (by omega)] at m4
      exact flat (by omega) h2 m4 m2

lemma foldl_add_eq {α : Type} (f : α → ℤ) : ∀ (l : List α) (s : ℤ),
    l.foldl (fun s p => s + f p) s = s + (l.map f).sum
  | [], s => by simp
  | p :: l, s => by rw [List.foldl_cons, foldl_add_eq f l, List.map_cons, List.sum_cons]; ring

lemma sum_map_range (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- A function of each entry back, from lines that lie below it. -/
lemma elemBack_le {line : ℕ → ℤ → ℤ × ℤ} {A x v : Array ℤ} {n : ℕ} (hv : v.size = n)
    (h : ∀ j < n, ∀ a, (line j a).1 * at0 x j + (line j a).2 ≤ a * at0 v j) :
    (elemBack line A n).1 + rowV (elemBack line A n).2 x ≤ rowV A v := by
  unfold elemBack
  dsimp only
  rw [Array.map_map, rowV_eq (n := n) (.inl (by simp)), rowV_eq (A := A) (n := n) (.inr hv.le),
    ← Array.foldl_toList, foldl_add_eq, zero_add, Array.toList_map, List.map_map,
    Array.toList_range, sum_map_range, ← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hj := mem_range.1 hj
  rw [at0_rangeMap, ite_eq_left hj]
  simp only [Function.comp_apply]
  split_ifs with ha
  · simp [ha]
  · have := h j hj (at0 A j); omega

lemma rowAdd_spec (d : ℤ) (row : Array (ℕ × ℤ)) {x acc : Array ℤ} (h : x.size ≤ acc.size)
    (hr : ∀ p ∈ row, p.1 < x.size) (z : ℤ) : (rowAdd d row acc).size = acc.size ∧
      rowV (rowAdd d row acc) x - z * ∑ j ∈ range acc.size, at0 (rowAdd d row acc) j =
        rowV acc x - z * ∑ j ∈ range acc.size, at0 acc j + d * rowSum z x row := by
  have hr' : ∀ p ∈ row.toList, p.1 < x.size := fun p hp => hr p (by simpa using hp)
  unfold rowAdd rowSum
  rw [← Array.foldl_toList, ← Array.foldl_toList, foldl_add_eq, zero_add]
  revert hr'
  generalize row.toList = ps
  intro hr'
  induction ps generalizing acc with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (acc := acc.modify p.1 (· + d * p.2)) (by simpa using h)
      fun q hq => hr' q (by simp [hq])
    rw [Array.size_modify] at h1 h2
    refine ⟨h1, ?_⟩
    have hp := hr' p (by simp)
    have hsum : ∑ j ∈ range acc.size, at0 (acc.modify p.1 (· + d * p.2)) j =
        ∑ j ∈ range acc.size, at0 acc j + d * p.2 := by
      rw [← sum_bump (j := p.1) (by omega)]
      refine sum_congr rfl fun k _ => ?_
      rw [at0_modify]
      by_cases hk : k = p.1
      · subst hk; simp [show p.1 < acc.size by omega]
      · simp [hk]
    rw [h2, rowV_modify h, hsum]
    simp only [List.map_cons, List.sum_cons]
    ring

lemma linRows_spec (rows : Array (Array (ℕ × ℤ))) (b : Array ℤ) {x : Array ℤ} (z : ℤ)
    (hr : ∀ row ∈ rows, ∀ p ∈ row, p.1 < x.size) : ∀ (As : List ℤ) (i : ℕ) (r : ℤ × Array ℤ),
    x.size ≤ r.2.size → (linRows rows b i As r).2.size = r.2.size ∧
      (linRows rows b i As r).1 + rowV (linRows rows b i As r).2 x -
          z * ∑ j ∈ range r.2.size, at0 (linRows rows b i As r).2 j =
        r.1 + rowV r.2 x - z * ∑ j ∈ range r.2.size, at0 r.2 j +
          rowL i As (Array.zipWith (fun row bi => bi + rowSum z x row) rows b)
  | [], i, r, _ => by simp [linRows, rowL]
  | A :: As, i, r, h => by
    rw [linRows, rowL, at0_zipWith]
    split_ifs with hc h2 h2
    · obtain ⟨k1, k2⟩ := linRows_spec rows b z hr As (i + 1) r h
      refine ⟨k1, ?_⟩
      have : A = 0 := by rcases hc with h | h; exacts [h, absurd (by omega) h]
      rw [k2, this]; ring
    · obtain ⟨k1, k2⟩ := linRows_spec rows b z hr As (i + 1) r h
      refine ⟨k1, ?_⟩
      rw [k2]; ring
    · have hi : i < rows.size := h2.1
      have e1 : rows.getD i #[] = rows[i] := by simp [Array.getD_eq_getD_getElem?, hi]
      have e2 : at0 b i = b[i] := by rw [at0_eq]; simp [h2.2]
      obtain ⟨m1, m2⟩ := rowAdd_spec A rows[i] h (hr _ (Array.getElem_mem hi)) z
      obtain ⟨k1, k2⟩ := linRows_spec rows b z hr As (i + 1)
        (r.1 + A * at0 b i, rowAdd A (rows.getD i #[]) r.2) (by rw [e1]; dsimp only; omega)
      dsimp only at k1 k2
      rw [e1] at k1 k2 ⊢
      rw [m1] at k1 k2
      refine ⟨k1, ?_⟩
      rw [k2, e2]
      linarith
    · push Not at hc
      omega

/-- **An affine map back is exact.** -/
lemma linBack_eq (rows : Array (Array (ℕ × ℤ))) (b A : Array ℤ) {x : Array ℤ} (z : ℤ)
    (hr : ∀ row ∈ rows, ∀ p ∈ row, p.1 < x.size) :
    (linBack z rows b A x.size).1 + rowV (linBack z rows b A x.size).2 x =
      rowV A (Array.zipWith (fun row bi => bi + rowSum z x row) rows b) := by
  obtain ⟨h1, h2⟩ := linRows_spec rows b z hr A.toList 0 (0, Array.replicate x.size 0) (by simp)
  rw [rowL_toList] at h2
  simp only [Array.size_replicate, rowV_zeros, at0_zeros, sum_const_zero] at h1 h2
  unfold linBack
  dsimp only
  generalize linRows rows b 0 A.toList (0, Array.replicate x.size 0) = r at *
  have e : r.2.foldl (· + ·) 0 = ∑ j ∈ range x.size, at0 r.2 j := by
    rw [← Array.foldl_toList, show (fun x y : ℤ => x + y) = fun s p => s + id p from rfl,
      foldl_add_eq, zero_add, List.map_id, ← h1, ← sum_map_range]
    congr 1
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    have : j < r.2.size := by simpa using hj
    simp [at0_eq, this]
  split_ifs with hz
  · subst hz; linarith
  · rw [e]; linarith

/-- A sum over a list of terms, less one of them. -/
lemma sum_sub_mem {ds : List (ℕ × ℤ)} {f g : ℕ × ℤ → ℤ} (h : ∀ p ∈ ds, f p ≤ g p) {q : ℕ × ℤ}
    (hq : q ∈ ds) : (ds.map f).sum - f q ≤ (ds.map g).sum - g q := by
  induction ds with
  | nil => simp at hq
  | cons p ps ih =>
    have hp := h p (by simp)
    have hs : (ps.map f).sum ≤ (ps.map g).sum :=
      List.sum_le_sum fun r hr => h r (by simp [hr])
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hq with rfl | hq'
    · omega
    · have := ih (fun r hr => h r (by simp [hr])) hq'; omega

lemma foldl_min_le {α : Type} (f : α → ℤ) : ∀ (l : List α) (m : ℤ),
    l.foldl (fun m q => min m (f q)) m ≤ m ∧ ∀ q ∈ l, l.foldl (fun m q => min m (f q)) m ≤ f q
  | [], m => by simp
  | p :: l, m => by
    obtain ⟨h1, h2⟩ := foldl_min_le f l (min m (f p))
    refine ⟨h1.trans (min_le_left _ _), fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact h1.trans (min_le_right _ _)
    · exact h2 q hq

/-- **A line below `a max x`**: with slopes for exactly the entries of the group. -/
lemma maxConst_le {l u x : Array ℤ} (hx : ∀ j, at0 l j ≤ at0 x j ∧ at0 x j ≤ at0 u j) (a : ℤ)
    {ds : List (ℕ × ℤ)} {g : Array ℕ} (hg : 0 < g.size) (hd : ds.map (·.1) = g.toList) :
    (ds.map fun p => p.2 * at0 x p.1).sum + maxConst l u a ds ≤ a * gmaxI x g := by
  obtain ⟨j, hj, he⟩ := gmaxI_mem x hg
  have hj' : j ∈ ds.map (·.1) := by rw [hd]; simpa using hj
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj'
  rw [he]
  have h1 := sum_sub_mem (ds := ds)
    (f := fun p => lowAt (-p.2) (at0 l p.1) (at0 u p.1)) (g := fun p => -p.2 * at0 x p.1)
    (fun p _ => lowAt_le (hx p.1).1 (hx p.1).2) hq
  have h2 := lowAt_le (c := a - q.2) (hx q.1).1 (hx q.1).2
  have h3 : (ds.map fun p => -p.2 * at0 x p.1).sum = -(ds.map fun p => p.2 * at0 x p.1).sum := by
    clear * -
    induction ds with
    | nil => simp
    | cons p ps ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have h4 : maxConst l u a ds ≤ (ds.map fun p => lowAt (-p.2) (at0 l p.1) (at0 u p.1)).sum -
      lowAt (-q.2) (at0 l q.1) (at0 u q.1) + lowAt (a - q.2) (at0 l q.1) (at0 u q.1) := by
    unfold maxConst
    cases ds with
    | nil => simp at hq
    | cons p ps =>
      dsimp only
      have := foldl_min_le (fun p' : ℕ × ℤ =>
        ((p :: ps).map fun p => lowAt (-p.2) (at0 l p.1) (at0 u p.1)).sum -
          lowAt (-p'.2) (at0 l p'.1) (at0 u p'.1) + lowAt (a - p'.2) (at0 l p'.1) (at0 u p'.1)) ps
        (((p :: ps).map fun p => lowAt (-p.2) (at0 l p.1) (at0 u p.1)).sum -
          lowAt (-p.2) (at0 l p.1) (at0 u p.1) + lowAt (a - p.2) (at0 l p.1) (at0 u p.1))
      rcases List.mem_cons.1 hq with rfl | hq
      · exact this.1
      · exact this.2 q hq
  rw [h3] at h1
  have e : (a - q.2) * at0 x q.1 = a * at0 x q.1 - q.2 * at0 x q.1 := by ring
  have e' : -q.2 * at0 x q.1 = -(q.2 * at0 x q.1) := by ring
  rw [e] at h2
  rw [e'] at h1
  linarith

lemma foldl_modify {x : Array ℤ} : ∀ (ds : List (ℕ × ℤ)) (acc : Array ℤ), x.size ≤ acc.size →
    (ds.foldl (fun acc p => acc.modify p.1 (· + p.2)) acc).size = acc.size ∧
      rowV (ds.foldl (fun acc p => acc.modify p.1 (· + p.2)) acc) x =
        rowV acc x + (ds.map fun p => p.2 * at0 x p.1).sum
  | [], acc, _ => by simp
  | p :: ds, acc, h => by
    obtain ⟨h1, h2⟩ := foldl_modify ds (acc.modify p.1 (· + p.2)) (by simpa using h)
    refine ⟨by rw [List.foldl_cons, h1, Array.size_modify], ?_⟩
    rw [List.foldl_cons, h2, rowV_modify h, List.map_cons, List.sum_cons]; ring

lemma poolBack_le {l u x : Array ℤ} (hx : ∀ j, at0 l j ≤ at0 x j ∧ at0 x j ≤ at0 u j)
    (groups : Array (Array ℕ)) (hg : ∀ g ∈ groups, 0 < g.size)
    (hs : Array (Option ℤ)) :
    ∀ (As : List ℤ) (k : ℕ) (r : ℤ × Array ℤ), x.size ≤ r.2.size →
      (poolBack l u groups hs k As r).1 + rowV (poolBack l u groups hs k As r).2 x ≤
        r.1 + rowV r.2 x + rowL k As (groups.map (gmaxI x))
  | [], k, r, _ => by simp [poolBack, rowL]
  | a :: As, k, r, h => by
    rw [poolBack, rowL]
    dsimp only
    split_ifs with h1 h2 h3
    · have := poolBack_le hx groups hg hs As (k + 1) r h
      have e : a * at0 (groups.map (gmaxI x)) k = 0 := by
        rcases h1 with h1 | h1
        · rw [h1, zero_mul]
        · rw [at0_out (by simpa using h1), mul_zero]
      omega
    all_goals
      push Not at h1
      have e : at0 (groups.map (gmaxI x)) k = gmaxI x (groups.getD k #[]) := by
        rw [at0_map', dite_eq_left_of_eq_true (eq_true h1.2)]
        simp [Array.getD_eq_getD_getElem?, h1.2]
      have hgk : 0 < (groups.getD k #[]).size := by
        have : groups.getD k #[] = groups[k]'h1.2 := by simp [Array.getD_eq_getD_getElem?, h1.2]
        rw [this]; exact hg _ (Array.getElem_mem h1.2)
      rw [e]
      generalize groups.getD k #[] = g at *
      generalize poolEntry l g a (hs.getD k none) = j at *
    · have := poolBack_le hx groups hg hs As (k + 1)
        (r.1, r.2.modify (j) (· + a)) (by simpa using h)
      rw [rowV_modify h] at this
      dsimp only at this
      have key : a * at0 x (j) ≤ a * gmaxI x g := by
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h2
        have hj : j ∈ g := by simpa using h2.1
        rcases h2.2 with ha | ha
        · exact mul_le_mul_of_nonneg_left (le_gmaxI x hj) ha
        · have hm : gmaxI x g = at0 x (j) := by
            refine le_antisymm (gmaxI_le hgk fun i hi => ?_) (le_gmaxI x hj)
            have := (Array.all_eq_true_iff_forall_mem.1 ha) i hi
            simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
            rcases this with rfl | h'
            · exact le_rfl
            · have := hx i; have := hx (j); omega
          rw [hm]
      omega
    · obtain ⟨m1, m2⟩ := foldl_modify (poolSlopes l u a g) r.2 h
      have := poolBack_le hx groups hg hs As (k + 1)
        (r.1 + maxConst l u a (poolSlopes l u a g),
          (poolSlopes l u a g).foldl (fun acc p => acc.modify p.1 (· + p.2)) r.2)
        (by dsimp only; omega)
      dsimp only at this
      rw [m2] at this
      have := maxConst_le hx a hgk h3.1
      omega
    · have := poolBack_le hx groups hg hs As (k + 1) (r.1 + lowAt a (gmaxI l g) (gmaxI u g), r.2) h
      dsimp only at this
      have := lowAt_le (c := a) (gmaxI_mono (fun j => (hx j).1) hgk)
        (gmaxI_mono (fun j => (hx j).2) hgk)
      omega

/-- **One operation back gives a lower bound**: of the coefficients `A` of its output, whatever the
slopes given. -/
theorem opBack_le {bs : Boxes} {vs : Array (Array ℤ)} (hB : Inv bs vs) (hs : List (ℕ × ℤ))
    {op : IOp} (hok : op.Ok vs)
    (hix : ∀ s z rows b bits, op = .lin s z rows b bits →
      ∀ row ∈ rows, ∀ p ∈ row, p.1 < (val vs s).size)
    (A : Array ℤ) (c : ℤ) {T : Table} (hr : ∀ s ∈ op.reads, s < T.size) :
    (opBack bs hs op A c T).1 + tabV (opBack bs hs op A c T).2 vs ≤
      c + tabV T vs + rowV A (op.eval vs) := by
  cases op with
  | lin s z rows b bits =>
    have h := linBack_eq rows b A z (hix s z rows b bits rfl)
    simp only [opBack]
    rw [tabV_addTo (hr s (by simp [IOp.reads])), (hB s).1, IOp.eval]
    omega
  | add p q bits =>
    simp only [opBack]
    rw [tabV_addTo (by rw [addTo_size]; exact hr q (by simp [IOp.reads])),
      tabV_addTo (hr p (by simp [IOp.reads])), IOp.eval]
    have hs : (val vs p).size = (val vs q).size := hok
    have : rowV A (Array.zipWith (· + ·) (val vs p) (val vs q)) =
        rowV A (val vs p) + rowV A (val vs q) := by
      unfold rowV
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [at0_zipWith']
      split_ifs with hj
      · ring
      · rw [at0_out (x := val vs p) (by omega), at0_out (x := val vs q) (by omega)]; ring
    rw [this]; omega
  | pool s groups =>
    have h := poolBack_le (hB s).2.2 groups hok (hintArr groups.size hs) A.toList 0
      (0, Array.replicate (boxOf bs s).1.size 0) (by simp [(hB s).1])
    rw [rowL_toList, rowV_zeros] at h
    simp only [opBack]
    rw [tabV_addTo (hr s (by simp [IOp.reads])), IOp.eval]
    omega
  | requant s laws z =>
    obtain ⟨x1, x2, x3⟩ := hB s
    obtain ⟨h1, h2⟩ := hok
    simp only [opBack]
    rw [tabV_addTo (hr s (by simp [IOp.reads])), IOp.eval]
    have h := elemBack_le (A := A) (x := val vs s)
      (v := Array.zipWith (fun (L : Law) x => z + L.run x) laws (val vs s))
      (n := (boxOf bs s).1.size)
      (line := fun j a => requantLine (laws.getD j default) z (at0 (boxOf bs s).1 j)
        (at0 (boxOf bs s).2 j) a ((hintArr (boxOf bs s).1.size hs).getD j none))
      (by simp [h1, x1]) fun j hj a => by
        have hj' : j < laws.size := by omega
        have e : at0 (Array.zipWith (fun (L : Law) x => z + L.run x) laws (val vs s)) j =
            z + (laws.getD j default).run (at0 (val vs s) j) := by
          rw [at0_zipWith, dite_eq_left_of_eq_true (eq_true ⟨hj', by omega⟩), getD_mem hj', at0_eq,
            dite_eq_left_of_eq_true (eq_true (by omega))]
        rw [e]
        refine requantLine_le ?_ z (x3 j).1 (x3 j).2 a _
        rw [getD_mem hj']; exact h2 _ (Array.getElem_mem hj')
    omega
  | clamp s lo hi =>
    obtain ⟨x1, x2, x3⟩ := hB s
    simp only [opBack]
    rw [tabV_addTo (hr s (by simp [IOp.reads])), IOp.eval]
    have h := elemBack_le (A := A) (x := val vs s) (v := (val vs s).map (clampI lo hi))
      (n := (boxOf bs s).1.size)
      (line := fun j a => clampLine lo hi (at0 (boxOf bs s).1 j)
        (at0 (boxOf bs s).2 j) a ((hintArr (boxOf bs s).1.size hs).getD j none))
      (by simp [x1]) fun j hj a => by
        rw [at0_map, ite_eq_left (by omega)]
        exact clampLine_le hok (x3 j).1 (x3 j).2 a _
    omega

/-- Going back one operation keeps the size of the table, and touches only the nodes it reads. -/
lemma opBack_table (bs : Boxes) (hs : List (ℕ × ℤ)) (op : IOp) (A : Array ℤ) (c : ℤ) (T : Table) :
    (opBack bs hs op A c T).2.size = T.size ∧
      ∀ k, (∀ s ∈ op.reads, k ≠ s) → (opBack bs hs op A c T).2.getD k #[] = T.getD k #[] := by
  have one : ∀ (T : Table) (s k : ℕ) (v : Array ℤ), k ≠ s →
      (addTo T s v).getD k #[] = T.getD k #[] := fun T s k v h => by
    rw [getD_addTo, ite_eq_right (fun h' => h h'.1)]
  cases op with
  | add a b _ =>
    refine ⟨by simp only [opBack, addTo_size], fun k hk => ?_⟩
    simp only [opBack]
    rw [one _ _ _ _ (hk b (by simp [IOp.reads])), one _ _ _ _ (hk a (by simp [IOp.reads]))]
  | lin s _ _ _ _ => exact ⟨addTo_size _ _ _, fun k hk => one _ _ _ _ (hk s (by simp [IOp.reads]))⟩
  | pool s _ => exact ⟨addTo_size _ _ _, fun k hk => one _ _ _ _ (hk s (by simp [IOp.reads]))⟩
  | requant s _ _ => exact ⟨addTo_size _ _ _, fun k hk => one _ _ _ _ (hk s (by simp [IOp.reads]))⟩
  | clamp s _ _ => exact ⟨addTo_size _ _ _, fun k hk => one _ _ _ _ (hk s (by simp [IOp.reads]))⟩

/-- **Parts of the coefficients bounded by the box** leave a lower bound. -/
lemma takeBox_le {lu : Box} {x : Array ℤ} (hx : BoxI lu x) : ∀ (ts : List (ℕ × ℤ)) (c : ℤ)
    (A : Array ℤ), (takeBox lu ts c A).1 + rowV (takeBox lu ts c A).2 x ≤ c + rowV A x
  | [], c, A => le_rfl
  | p :: ts, c, A => by
    unfold takeBox
    rw [List.foldl_cons]
    dsimp only
    split_ifs with h
    · refine (takeBox_le hx ts _ _).trans ?_
      have := lowAt_le (c := p.2) (hx.2.2 p.1).1 (hx.2.2 p.1).2
      have e := rowV_modify (A := A) (x := x) (by have := hx.1; omega) p.1 (-p.2)
      simp only [← sub_eq_add_neg] at e
      rw [e]; linarith
    · exact takeBox_le hx ts c A

lemma boxLow_le {lu : Box} {x : Array ℤ} (hx : BoxI lu x) : ∀ (As : List ℤ) (j : ℕ),
    boxLow lu j As ≤ rowL j As x
  | [], _ => le_rfl
  | a :: As, j => by
    rw [boxLow, rowL]
    have := lowAt_le (c := a) (hx.2.2 j).1 (hx.2.2 j).2
    have := boxLow_le hx As (j + 1)
    omega

/-! ### A run of the network -/

/-- What the vectors of the nodes satisfy: each operation reads nodes before its own, and gives the
next one, within the conditions that its bounds need. -/
structure Good (ops : Array IOp) (vs : Array (Array ℤ)) : Prop where
  /-- Operations read nodes before their own. -/
  before : ∀ i < ops.size, ∀ s ∈ (ops.getD i default).reads, s ≤ i
  /-- Each node is the output of its operation. -/
  next : ∀ i < ops.size, val vs (i + 1) = (ops.getD i default).eval vs
  /-- The conditions of the operations. -/
  ok : ∀ i < ops.size, (ops.getD i default).Ok vs
  /-- The rows of the affine maps read entries that exist. -/
  index : ∀ i < ops.size, ∀ s z rows b bits, ops.getD i default = .lin s z rows b bits →
    ∀ row ∈ rows, ∀ p ∈ row, p.1 < (val vs s).size

/-- **Going back through the operations gives a lower bound**, whatever a leaf gives. -/
theorem goBack_le {ops : Array IOp} {vs : Array (Array ℤ)} (hG : Good ops vs) {bs : Boxes}
    (hB : Inv bs vs) (L : Leaf) : ∀ n ≤ ops.size, ∀ (c : ℤ) (T : Table), n < T.size →
      (∀ k, n < k → T.getD k #[] = #[]) → goBack ops bs L n c T ≤ c + tabV T vs
  | 0, _, c, T, hT, hk => by
    have h := boxLow_le (hB 0) (T.getD 0 #[]).toList 0
    rw [rowL_toList] at h
    have : tabV T vs = rowV (T.getD 0 #[]) (val vs 0) := by
      unfold tabV
      rw [sum_eq_single 0]
      · intro k _ hk0
        rw [hk k (by omega), rowV_empty]
      · intro h0; exact absurd (mem_range.2 hT) h0
    simp only [goBack]
    omega
  | n + 1, hn, c, T, hT, hk => by
    have hc := tabV_clear T (n + 1) vs
    rw [goBack]
    dsimp only
    generalize hA : T.getD (n + 1) #[] = A at hc ⊢
    split_ifs with hAe
    · refine goBack_le hG hB L n (by omega) c T (by omega) fun k hk' => ?_
      rcases Nat.lt_or_ge (n + 1) k with h | h
      · exact hk k h
      · obtain rfl : k = n + 1 := by omega
        rw [hA]; exact Array.isEmpty_iff.1 hAe
    · have hs : (T.setIfInBounds (n + 1) #[]).size = T.size := by simp
      have hclear := getD_clear T (n + 1)
      generalize T.setIfInBounds (n + 1) #[] = T' at hc hs hclear ⊢
      have hb := hG.before n (by omega)
      have hv := hG.next n (by omega)
      have hok := hG.ok n (by omega)
      have hix := hG.index n (by omega)
      have ht := takeBox_le (hB (n + 1)) (L.parts.getD (n + 1) []) c A
      generalize takeBox (boxOf bs (n + 1)) (L.parts.getD (n + 1) []) c A = r at ht ⊢
      generalize ops.getD n default = op at hb hok hv hix ⊢
      obtain ⟨t1, t2⟩ := opBack_table bs (L.slopes.getD n []) op r.2 r.1 T'
      refine (goBack_le hG hB L n (by omega) _ _ (by rw [t1, hs]; omega) fun k hk' => ?_).trans ?_
      · rw [t2 k fun s hs' => by have := hb s hs'; omega, hclear]
        split_ifs with h
        · rfl
        · exact hk k (by omega)
      · have h := opBack_le hB (L.slopes.getD n []) hok hix r.2 r.1 (T := T')
          fun s hs' => by have := hb s hs'; omega
        rw [← hv] at h
        omega

lemma getD_replicate (n k : ℕ) : (Array.replicate n (#[] : Array ℤ)).getD k #[] = #[] := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split_ifs <;> rfl

/-- **A lower bound of a form in one node.** -/
theorem nodeLow_le {ops : Array IOp} {vs : Array (Array ℤ)} (hG : Good ops vs) {bs : Boxes}
    (hB : Inv bs vs) (L : Leaf) {i : ℕ} (hi : i ≤ ops.size) (c : ℤ) (A : Array ℤ) :
    nodeLow ops bs L i c A ≤ c + rowV A (val vs i) := by
  unfold nodeLow
  refine (goBack_le hG hB L i hi c _ (by simp [addTo_size]) fun k hk => ?_).trans ?_
  · rw [getD_addTo, ite_eq_right (fun h => by have := h.1; omega), getD_replicate]
  · rw [tabV_addTo (by simp)]
    have : tabV (Array.replicate (i + 1) #[]) vs = 0 :=
      sum_eq_zero fun k _ => by rw [getD_replicate, rowV_empty]
    rw [this]; omega

/-! ### Narrower boxes -/

lemma boxOf_modify (bs : Boxes) (i k : ℕ) (f : Box → Box) :
    boxOf (bs.modify i f) k = if k = i ∧ i < bs.size then f (boxOf bs i) else boxOf bs k := by
  simp only [boxOf, Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases hk : i = k
  · subst hk
    by_cases hs : i < bs.size
    · simp [hs]
    · simp [hs]
  · have : ¬ k = i := fun h => hk h.symm
    simp [hk, this]

lemma narrow_inv {bs : Boxes} {vs : Array (Array ℤ)} (hB : Inv bs vs) {i j : ℕ} {p : ℤ × ℤ}
    (hp : p.1 ≤ at0 (val vs i) j ∧ at0 (val vs i) j ≤ p.2) : Inv (narrow bs i j p) vs := by
  intro k
  unfold narrow
  rw [boxOf_modify]
  split_ifs with h
  · obtain ⟨rfl, _⟩ := h
    obtain ⟨h1, h2, h3⟩ := hB k
    refine ⟨by simpa using h1, by simpa using h2, fun t => ?_⟩
    dsimp only
    rw [at0_modify, at0_modify]
    have := h3 t
    constructor
    · split_ifs with ht
      · obtain ⟨rfl, _⟩ := ht; exact max_le hp.1 this.1
      · exact this.1
    · split_ifs with ht
      · obtain ⟨rfl, _⟩ := ht; exact le_min hp.2 this.2
      · exact this.2
  · exact hB k

lemma again_inv {ops : Array IOp} {vs : Array (Array ℤ)} (hG : Good ops vs) {bs : Boxes}
    (hB : Inv bs vs) (i : ℕ) (hi : i < ops.size) : Inv (again ops bs i) vs := by
  unfold again
  cases h : (ops.getD i default).step bs with
  | none => exact hB
  | some r =>
    intro k
    dsimp only
    rw [boxOf_modify]
    split_ifs with hk
    · obtain ⟨rfl, _⟩ := hk
      obtain ⟨h1, h2, h3⟩ := hB (i + 1)
      obtain ⟨k1, k2, k3⟩ := (step_mem hB _ h).1
      rw [← hG.next i hi] at k1 k2 k3
      refine ⟨by simp [h1, k1], by simp [h2, k2], fun t => ?_⟩
      dsimp only
      rw [at0_zipWith', at0_zipWith', h1, h2, k1, k2]
      split_ifs with ht
      · exact ⟨max_le (h3 t).1 (k3 t).1, le_min (h3 t).2 (k3 t).2⟩
      · rw [at0_out (x := val vs (i + 1)) (by omega)]; exact ⟨le_rfl, le_rfl⟩
    · exact hB k

lemma foldl_inv {α : Type} {P : Boxes → Prop} (f : Boxes → α → Boxes) : ∀ (l : List α) (bs : Boxes),
    P bs → (∀ bs, ∀ a ∈ l, P bs → P (f bs a)) → P (l.foldl f bs)
  | [], _, h, _ => h
  | a :: l, bs, h, hf => foldl_inv f l _ (hf bs a (by simp) h)
      fun bs b hb => hf bs b (by simp [hb])

lemma refresh_inv {ops : Array IOp} {vs : Array (Array ℤ)} (hG : Good ops vs) {bs : Boxes}
    (hB : Inv bs vs) (i : ℕ) : Inv (refresh ops bs i) vs :=
  foldl_inv (P := fun bs => Inv bs vs) _ _ _ hB fun _ k hk h =>
    again_inv hG h _ (by have := List.mem_range.1 hk; omega)

lemma rowV_unit (j : ℕ) (s : ℤ) (x : Array ℤ) : rowV (unitArr j s) x = s * at0 x j := by
  unfold rowV
  have hsz : (unitArr j s).size = j + 1 := by simp [unitArr]
  rw [hsz, sum_eq_single j]
  · congr 1; rw [at0_eq]; simp [unitArr]
  · intro k hk hkj
    have hk' := mem_range.1 hk
    have : at0 (unitArr j s) k = 0 := by
      have hne : ¬ j = k := fun h => hkj h.symm
      simp only [at0, unitArr, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, hne,
        ite_false, Array.getElem?_replicate]
      split_ifs; rfl
    rw [this, zero_mul]
  · intro h; exact absurd (mem_range.2 (Nat.lt_succ_self j)) h

lemma unit_pos : 0 < unit := by unfold unit; positivity

lemma entryRange_mem {ops : Array IOp} {vs : Array (Array ℤ)} (hG : Good ops vs) {bs : Boxes}
    (hB : Inv bs vs) {i : ℕ} (hi : i ≤ ops.size) (j : ℕ) :
    (entryRange ops bs i j).1 ≤ at0 (val vs i) j ∧
      at0 (val vs i) j ≤ (entryRange ops bs i j).2 := by
  have h1 := nodeLow_le hG hB {} hi 0 (unitArr j unit)
  have h2 := nodeLow_le hG hB {} hi 0 (unitArr j (-unit))
  rw [rowV_unit] at h1 h2
  unfold entryRange
  dsimp only
  generalize at0 (val vs i) j = t at *
  constructor
  · have : -t ≤ -nodeLow ops bs {} i 0 (unitArr j unit) / unit := by
      rw [Int.le_ediv_iff_mul_le unit_pos]; linarith
    omega
  · rw [Int.le_ediv_iff_mul_le unit_pos]; linarith

lemma ranges_inv {ops : Array IOp} {vs : Array (Array ℤ)} (hG : Good ops vs) {bs : Boxes}
    (hB : Inv bs vs) : Inv (ranges ops bs) vs := by
  refine foldl_inv (P := fun bs => Inv bs vs) _ _ _ hB fun bs i hi h => ?_
  have hi := List.mem_range.1 hi
  have h' := again_inv hG h i hi
  dsimp only
  generalize again ops bs i = bs' at h'
  unfold narrowNode
  rw [Par.map_eq]
  refine foldl_inv (P := fun bs => Inv bs vs) _ _ _ h' fun bs'' q hq h'' => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hq
  exact narrow_inv h'' (entryRange_mem hG h' (by omega) j)

lemma cutAt_inv {ops : Array IOp} {vs : Array (Array ℤ)} (hG : Good ops vs) {bs : Boxes}
    (hB : Inv bs vs) {i j : ℕ} {p : ℤ × ℤ}
    (hp : p.1 ≤ at0 (val vs i) j ∧ at0 (val vs i) j ≤ p.2) : Inv (cutAt ops bs i j p) vs :=
  refresh_inv hG (narrow_inv hB hp) i

/-! ### The claims -/

/-- `Σ c_i y_i` for integer weights and an integer vector. -/
def dotI (c : List ℤ) (y : Array ℤ) : ℤ := ∑ i ∈ range c.length, c.getD i 0 * at0 y i

/-- An inequality `c · y ≤ d` holds for the output `y`. -/
def Ineq.Holds (q : Ineq) (y : Array ℤ) : Prop := dotI q.1 y ≤ q.2

lemma dotI_eq (c : List ℤ) (y : Array ℤ) : dotI c y = rowL 0 c y := by
  rw [rowL_eq]; simp [dotI]

lemma rowV_toArray (c : List ℤ) (y : Array ℤ) : rowV c.toArray y = dotI c y := by
  rw [dotI_eq, ← rowL_toList]

lemma rowL_scale (y : Array ℤ) (w : ℤ) : ∀ (c : List ℤ) (j : ℕ),
    rowL j (c.map fun a => -(a * w)) y = -w * rowL j c y
  | [], _ => by simp [rowL]
  | a :: c, j => by rw [List.map_cons, rowL, rowL, rowL_scale y w c]; ring

lemma rowL_axpy (w : ℤ) (y : Array ℤ) : ∀ (c x : List ℤ) (j : ℕ),
    rowL j (axpy w c x) y = rowL j x y + w * rowL j c y
  | [], x, j => by simp [axpy, rowL]
  | a :: c, [], j => by simp only [axpy, rowL, rowL_axpy w y c]; ring
  | a :: c, b :: x, j => by rw [axpy, rowL, rowL_axpy w y c]; simp only [rowL]; ring

lemma combo_spec (y : Array ℤ) : ∀ qs : List (ℤ × Ineq),
    (combo qs).2 - dotI (combo qs).1 y = (qs.map fun q => q.1 * (q.2.2 - dotI q.2.1 y)).sum
  | [] => by simp [combo, dotI]
  | (w, c, d) :: qs => by
    have := combo_spec y qs
    simp only [dotI_eq] at this ⊢
    simp only [combo, List.map_cons, List.sum_cons, rowL_axpy]
    rw [← this]; ring

/-- **A clause that passes holds.** -/
lemma clauseOk_sound {ops : Array IOp} {vs : Array (Array ℤ)} (hG : Good ops vs) {bs : Boxes}
    (hB : Inv bs vs) {L : Leaf} {cl : List Ineq} (h : clauseOk ops bs L cl = true) :
    ∃ q ∈ cl, Ineq.Holds q (val vs ops.size) := by
  by_contra hc
  push Not at hc
  simp only [clauseOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hw, hlow⟩ := h
  have h1 : clauseLow ops bs L cl ≤ _ := nodeLow_le hG hB L le_rfl _ _
  rw [rowV_toArray, dotI_eq, rowL_scale, ← dotI_eq] at h1
  have h2 := combo_spec (val vs ops.size) ((weightsOf L cl).zip cl)
  generalize combo ((weightsOf L cl).zip cl) = r at h1 h2
  have h3 : ((((weightsOf L cl).zip cl)).map fun q =>
      q.1 * (q.2.2 - dotI q.2.1 (val vs ops.size))).sum ≤
        -((((weightsOf L cl).zip cl)).map (·.1)).sum := by
    have hq : ∀ q ∈ (weightsOf L cl).zip cl, q.1 * (q.2.2 - dotI q.2.1 (val vs ops.size)) ≤
        -q.1 := by
      intro q hq
      have k1 := hw q.1 (List.of_mem_zip hq).1
      have k2 : ¬ dotI q.2.1 (val vs ops.size) ≤ q.2.2 := hc q.2 (List.of_mem_zip hq).2
      nlinarith
    revert hq
    generalize (weightsOf L cl).zip cl = qs
    intro hq
    induction qs with
    | nil => simp
    | cons q qs ih =>
      have := ih fun p hp => hq p (by simp [hp])
      have := hq q (by simp)
      simp only [List.map_cons, List.sum_cons]
      omega
  generalize ((((weightsOf L cl).zip cl)).map (·.1)).sum = W at *
  have h4 : (r.2 - dotI r.1 (val vs ops.size)) * unit ≤ -W * unit :=
    mul_le_mul_of_nonneg_right (by omega) unit_pos.le
  linarith

lemma leavesOk_sound {ops : Array IOp} {vs : Array (Array ℤ)} (hG : Good ops vs) {bs : Boxes}
    (hB : Inv bs vs) : ∀ (cls : List (List Ineq)) (ls : List Leaf),
    leavesOk ops bs cls ls = true → ∀ cl ∈ cls, ∃ q ∈ cl, Ineq.Holds q (val vs ops.size)
  | [], _, _, _, h => by simp at h
  | cl :: cls, ls, h, c, hc => by
    simp only [leavesOk, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hc with rfl | hc
    · exact clauseOk_sound hG hB h.1
    · exact leavesOk_sound hG hB cls _ h.2 c hc

/-- No vector lies in an empty box. -/
lemma isEmpty_false {bs : Boxes} {vs : Array (Array ℤ)} (hB : Inv bs vs) :
    bs.any isEmpty = false := by
  rw [Array.any_eq_false]
  intro i hi
  have hb : boxOf bs i = bs[i] := by simp [boxOf, Array.getD_eq_getD_getElem?, hi]
  obtain ⟨-, -, h3⟩ := hB i
  rw [hb] at h3
  simp only [isEmpty, Array.any_eq_true, not_exists]
  intro j hj
  simp only [Array.size_zipWith] at hj
  have := h3 j
  rw [at0_eq bs[i].1, at0_eq bs[i].2, dite_eq_left_of_eq_true (eq_true (by omega)),
    dite_eq_left_of_eq_true (eq_true (by omega))] at this
  simp only [Array.getElem_zipWith, id_eq, decide_eq_true_eq]
  omega

lemma treeOk_sound {ops : Array IOp} {vs : Array (Array ℤ)} (hG : Good ops vs)
    {cls : List (List Ineq)} : ∀ (t : Tree) (bs : Boxes), Inv bs vs → treeOk ops cls bs t = true →
      ∀ cl ∈ cls, ∃ q ∈ cl, Ineq.Holds q (val vs ops.size)
  | .leaf ls, bs, hB, h => by
    simp only [treeOk, isEmpty_false hB, Bool.false_or] at h
    exact leavesOk_sound hG hB cls ls h
  | .split i j v t0 t1, bs, hB, h => by
    simp only [treeOk, Bool.and_eq_true] at h
    have hx := (hB i).2.2 j
    rcases le_or_gt (at0 (val vs i) j) v with hv | hv
    · exact treeOk_sound hG t0 _ (cutAt_inv hG hB ⟨hx.1, hv⟩) h.1
    · exact treeOk_sound hG t1 _
        (cutAt_inv hG hB (p := (v + 1, at0 (boxOf bs i).2 j)) ⟨hv, hx.2⟩) h.2
  | .ranges t, bs, hB, h => treeOk_sound hG t _ (ranges_inv hG hB) h

lemma parts_sound {ops : Array IOp} {vs : Array (Array ℤ)} (hG : Good ops vs)
    {cls : List (List Ineq)} (t : Tree) (bs : Boxes) (hB : Inv bs vs)
    (h : ∀ p ∈ parts ops bs t, treeOk ops cls p.1 p.2 = true) :
    ∀ cl ∈ cls, ∃ q ∈ cl, Ineq.Holds q (val vs ops.size) := by
  refine treeOk_sound hG t bs hB ?_
  clear hB hG
  induction t generalizing bs with
  | leaf ls => exact h (bs, .leaf ls) (by simp [parts])
  | ranges t ih => exact ih _ (by simpa only [parts] using h)
  | split i j v t0 t1 h0 h1 =>
    simp only [treeOk, Bool.and_eq_true]
    simp only [parts, List.mem_append] at h
    exact ⟨h0 _ fun p hp => h p (.inl hp), h1 _ fun p hp => h p (.inr hp)⟩

/-! ### The vectors of the nodes -/

lemma val_push (vs : Array (Array ℤ)) (v : Array ℤ) (k : ℕ) :
    val (vs.push v) k = if k = vs.size then v else val vs k := by
  simp only [val, Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split_ifs <;> rfl

/-- An operation reads its nodes only. -/
lemma eval_congr {vs vs' : Array (Array ℤ)} (op : IOp)
    (h : ∀ s ∈ op.reads, val vs s = val vs' s) : op.eval vs = op.eval vs' := by
  cases op <;> simp only [IOp.reads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h <;> simp only [IOp.eval, h]

lemma foldl_val (ops : List IOp) : ∀ (vs : Array (Array ℤ)),
    (ops.foldl (fun vs op => vs.push (op.eval vs)) vs).size = vs.size + ops.length ∧
      ∀ k < vs.size, val (ops.foldl (fun vs op => vs.push (op.eval vs)) vs) k = val vs k := by
  induction ops with
  | nil => intro vs; exact ⟨rfl, fun _ _ => rfl⟩
  | cons op ops ih =>
    intro vs
    obtain ⟨h1, h2⟩ := ih (vs.push (op.eval vs))
    simp only [List.foldl_cons, List.length_cons]
    refine ⟨by rw [h1, Array.size_push]; omega, fun k hk => ?_⟩
    rw [h2 k (by rw [Array.size_push]; omega), val_push, ite_eq_right (by omega)]

lemma run_zero (ops : Array IOp) (x : Array ℤ) : val (run ops x) 0 = x :=
  ((foldl_val ops.toList #[x]).2 0 (by simp)).trans (by simp [val])

lemma run_size (ops : Array IOp) (x : Array ℤ) : (run ops x).size = ops.size + 1 := by
  unfold run; rw [(foldl_val _ _).1]; simp [Nat.add_comm]

/-- **In a well-formed graph, each node is the output of its operation.** -/
theorem run_next {ops : Array IOp} (h : wellFormed ops = true) (x : Array ℤ) :
    ∀ i < ops.size, val (run ops x) (i + 1) = (ops.getD i default).eval (run ops x) := by
  simp only [wellFormed, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  intro i hi
  have hi' : i < ops.toList.length := by simpa using hi
  have hsplit : ops.toList = ops.toList.take i ++ ops.toList[i] :: ops.toList.drop (i + 1) := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  have hop : ops.getD i default = ops.toList[i] := by
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]
  set pre := (ops.toList.take i).foldl (fun vs op => vs.push (op.eval vs)) #[x] with hpre
  have hsize : pre.size = i + 1 := by
    rw [hpre, (foldl_val _ _).1, List.length_take, min_eq_left hi'.le]; simp [Nat.add_comm]
  have hrun : run ops x = (ops.toList.drop (i + 1)).foldl
      (fun vs op => vs.push (op.eval vs)) (pre.push ((ops.toList[i]).eval pre)) := by
    unfold run
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons]
  have hnode := (foldl_val (ops.toList.drop (i + 1)) (pre.push ((ops.toList[i]).eval pre))).2
  rw [← hrun] at hnode
  rw [hnode (i + 1) (by simp [hsize]), val_push, hsize, ite_eq_left rfl, hop]
  refine eval_congr _ fun s hs => ?_
  have := h i hi s (by rw [hop]; exact hs)
  rw [hnode s (by simp [hsize]; omega), val_push, hsize, ite_eq_right (by omega)]

lemma boxI_empty : BoxI (#[], #[]) #[] := ⟨rfl, rfl, fun _ => by simp [at0]⟩

/-- **Going forward**: the boxes hold the nodes, and every operation meets its conditions and fits
its 32-bit numbers. -/
theorem forward_inv {ops : Array IOp} {vs : Array (Array ℤ)}
    (hb : ∀ i < ops.size, ∀ s ∈ (ops.getD i default).reads, s ≤ i)
    (hn : ∀ i < ops.size, val vs (i + 1) = (ops.getD i default).eval vs) {l u : Array ℤ}
    (hx : BoxI (l, u) (val vs 0)) : ∀ n ≤ ops.size, ∀ bs, forward ops l u n = some bs →
      bs.size = n + 1 ∧ (∀ i ≤ n, BoxI (boxOf bs i) (val vs i)) ∧
        ∀ i < n, (ops.getD i default).Ok vs ∧ (ops.getD i default).Fits vs
  | 0, _, bs, h => by
    simp only [forward] at h
    split_ifs at h
    obtain rfl := Option.some.inj h
    refine ⟨rfl, fun i hi => ?_, fun i hi => absurd hi (by omega)⟩
    obtain rfl : i = 0 := by omega
    simpa [boxOf] using hx
  | n + 1, hn1, bs, h => by
    rw [forward] at h
    cases hf : forward ops l u n with
    | none => simp [hf] at h
    | some bs' =>
      simp only [hf] at h
      cases hs : (ops.getD n default).step bs' with
      | none => simp only [hs, reduceCtorEq] at h
      | some r =>
        simp only [hs] at h
        obtain rfl := Option.some.inj h
        obtain ⟨h1, h2, h3⟩ := forward_inv hb hn hx n (by omega) bs' hf
        -- the step reads only nodes up to `n`: run it on the vectors cut there
        have hcut : ∀ k, val (vs.extract 0 (n + 1)) k = if k ≤ n then val vs k else #[] := by
          intro k
          simp only [val, Array.getD_eq_getD_getElem?, Array.getElem?_extract]
          by_cases hk : k ≤ n
          · by_cases hk' : k < vs.size
            · simp [hk, hk']
            · have : vs[k]? = none := Array.getElem?_eq_none (by omega)
              simp [hk, this]
          · simp only [hk, ite_false]
            split_ifs with h
            · omega
            · rfl
        have hcongr : ∀ s ∈ (ops.getD n default).reads,
            val (vs.extract 0 (n + 1)) s = val vs s := fun s hs' => by
          rw [hcut, ite_eq_left (hb n (by omega) s hs')]
        have hI : Inv bs' (vs.extract 0 (n + 1)) := fun k => by
          rw [hcut]
          split_ifs with hk
          · exact h2 k hk
          · have : boxOf bs' k = (#[], #[]) := by
              simp [boxOf, Array.getD_eq_getD_getElem?,
                Array.getElem?_eq_none (by omega : bs'.size ≤ k)]
            rw [this]; exact boxI_empty
        obtain ⟨s1, s2, s3⟩ := step_mem hI _ hs
        rw [eval_congr _ hcongr, ← hn n (by omega)] at s1
        have s2' : (ops.getD n default).Ok vs := by
          revert s2 hcongr
          cases ops.getD n default <;> intro hcongr s2 <;>
            simp only [IOp.reads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
              forall_eq] at hcongr <;> simp only [IOp.Ok, hcongr] at s2 ⊢ <;> exact s2
        have s3' : (ops.getD n default).Fits vs := by
          revert s3 hcongr
          cases ops.getD n default <;> intro hcongr s3 <;>
            simp only [IOp.reads, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
              forall_eq] at hcongr <;> simp only [IOp.Fits, hcongr] at s3 ⊢ <;> exact s3
        have hpush : ∀ k, boxOf (bs'.push r) k = if k = n + 1 then r else boxOf bs' k := fun k => by
          simp only [boxOf, Array.getD_eq_getD_getElem?, Array.getElem?_push, h1]
          split_ifs <;> rfl
        refine ⟨by simp [h1], fun i hi => ?_, fun i hi => ?_⟩
        · rw [hpush]
          split_ifs with hi'
          · subst hi'; exact s1
          · exact h2 i (by omega)
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · exact h3 i hi
          · exact ⟨s2', s3'⟩

/-! ### Soundness -/

/-- What a passing check says of the run from an input of the box. -/
lemma check_run {Q : Query} {t : Tree} (h : check Q t = true) {x : Array ℤ}
    (hx : BoxI (Q.lo, Q.hi) x) :
    (∀ i < Q.ops.size, (Q.ops.getD i default).Fits (run Q.ops x)) ∧
      ∀ cl ∈ Q.clauses, ∃ q ∈ cl, Ineq.Holds q (out Q.ops x) := by
  unfold check at h
  cases hf : forward Q.ops Q.lo Q.hi Q.ops.size with
  | none => simp [hf] at h
  | some bs =>
    simp only [hf, Bool.and_eq_true, Par.map_eq, List.all_map, List.all_eq_true,
      Function.comp_apply, id_eq] at h
    obtain ⟨⟨hw, hix⟩, hall⟩ := h
    have hb : ∀ i < Q.ops.size, ∀ s ∈ (Q.ops.getD i default).reads, s ≤ i := by
      simpa only [wellFormed, List.all_eq_true, List.mem_range, decide_eq_true_eq] using hw
    have hn := run_next hw x
    obtain ⟨h1, h2, h3⟩ := forward_inv hb hn (l := Q.lo) (u := Q.hi) (by rw [run_zero]; exact hx)
      _ le_rfl bs hf
    have hB : Inv bs (run Q.ops x) := fun k => by
      rcases Nat.lt_or_ge Q.ops.size k with hk | hk
      · have e1 : boxOf bs k = (#[], #[]) := by
          simp [boxOf, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_none (by omega : bs.size ≤ k)]
        have e2 : val (run Q.ops x) k = #[] := by
          simp [val, Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_none (by rw [run_size]; omega : (run Q.ops x).size ≤ k)]
        rw [e1, e2]; exact boxI_empty
      · exact h2 k hk
    refine ⟨fun i hi => (h3 i hi).2, ?_⟩
    refine parts_sound ⟨hb, hn, fun i hi => (h3 i hi).1, fun i hi s z rows b bits he => ?_⟩
      t bs hB hall
    have hm : (Q.ops.getD i default) ∈ Q.ops := by
      rw [getD_mem hi]; exact Array.getElem_mem hi
    have := (Array.all_eq_true_iff_forall_mem.1 hix) _ hm
    rw [he] at this
    simp only [Array.all_eq_true_iff_forall_mem, decide_eq_true_eq] at this
    intro row hr p hp
    have := this row hr p hp
    rwa [(hB s).1] at this

/-- **If the check passes, the outputs for every integer input of the box satisfy the claim**: every
clause has an inequality `c · y ≤ d` that holds for the output `y` of the network, computed in
integers with the requantisation laws named. Which one may depend on the input. -/
theorem sound {Q : Query} {t : Tree} (h : check Q t = true) {x : Array ℤ}
    (hx : BoxI (Q.lo, Q.hi) x) : ∀ cl ∈ Q.clauses, ∃ q ∈ cl, Ineq.Holds q (out Q.ops x) :=
  (check_run h hx).2

/-- **If the check passes, no accumulator and no 32-bit number of the network overflows**, for any
integer input of the box, whatever the order of the sums: the runtime's 32-bit integers then hold
the exact values that `out` is made of. -/
theorem check_fits {Q : Query} {t : Tree} (h : check Q t = true) {x : Array ℤ}
    (hx : BoxI (Q.lo, Q.hi) x) :
    ∀ i < Q.ops.size, (Q.ops.getD i default).Fits (run Q.ops x) := (check_run h hx).1

/-! ### Convolutions -/

/-- `Σ w (x_j − z)` over a list. -/
def listSum (z : ℤ) (x : Array ℤ) (row : List (ℕ × ℤ)) : ℤ :=
  (row.map fun p => p.2 * (at0 x p.1 - z)).sum

lemma rowSum_eq (z : ℤ) (x : Array ℤ) (row : List (ℕ × ℤ)) :
    rowSum z x row.toArray = listSum z x row := by
  unfold rowSum listSum
  rw [← Array.foldl_toList, foldl_add_eq, zero_add]

lemma listSum_flatMap (z : ℤ) (x : Array ℤ) (f : ℕ → List (ℕ × ℤ)) (n : ℕ) :
    listSum z x ((List.range n).flatMap f) = ∑ c ∈ range n, listSum z x (f c) := by
  rw [← sum_map_range]
  generalize List.range n = l
  induction l with
  | nil => simp [listSum]
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]
    simp [listSum]

/-- **A sparse row of `Window.convRow` is a convolution**: for output channel with kernel `K` at the
position `(r, s)`, it gives `Σ_{c, a, b} K(c, a, b) (x(first + c, r · sh + a − pt, s · sw + b − pl)
− z)`, where a position outside the image (the padding) counts as the zero point `z`, so 0. With
`m = 1` and `first` the output channel this is a depthwise convolution. -/
theorem convRow_sum (w : Window) (K : ℕ → ℕ → ℕ → ℤ) (first m r s : ℕ) (z : ℤ) (x : Array ℤ) :
    rowSum z x (w.convRow K first m r s).toArray =
      ∑ c ∈ range m, ∑ a ∈ range w.kh, ∑ b ∈ range w.kw,
        K c a b * match w.pos r s a b with
          | some p => at0 x (w.idx (first + c) p.1 p.2) - z
          | none => 0 := by
  rw [rowSum_eq, Window.convRow, listSum_flatMap]
  refine sum_congr rfl fun c _ => ?_
  rw [listSum_flatMap]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_map_range]
  generalize List.range w.kw = l
  induction l with
  | nil => simp [listSum]
  | cons b l ih =>
    rw [List.map_cons, List.sum_cons, ← ih, List.filterMap_cons]
    by_cases hk : K c a b = 0
    · simp [hk]
    · cases hp : w.pos r s a b with
      | none => simp [hk]
      | some p => simp [hk, listSum]

end IntGraph

end NeuralNet

end Englib
