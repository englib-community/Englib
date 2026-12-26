/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Graph.Defs
public import Englib.Core.NeuralNet.TrigLine
public import Englib.Core.NeuralNet
public import Englib.Core.Elementary.ExpInt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Networks as graphs of operations: bounds on the outputs over a box of inputs

`Englib.Core.NeuralNet` bounds a chain of dense layers with ReLU between them. Networks in use
have more: convolutions (sparse affine maps), batch normalisations (affine maps, folded into the
layer before them at inference), residual connections (sums), max pooling, leaky ReLUs, sigmoids,
tanh and softmax. This module takes a network as a list of operations, each reading the vectors
of earlier nodes (`GOp`), and gives them their meaning over the real numbers (`GOp.evalR`).

**The bound.** Each operation maps boxes to boxes (interval bound propagation), in exact
rational arithmetic:
- an affine map by the sign of each weight (`sdotLo`, `sdotHi`);
- ReLU, max pooling and the leaky ReLU of slope `a ≥ 0` (also `a > 1`) at the ends, as they are
  monotone in each input; the leaky ReLU of slope `a < 0` (not monotone: `a = −1` is `|x|`) by
  its least value, at an end or at its kink 0, and its greatest, at an end (`leaky_mem`);
- the sigmoid and tanh at the ends too, with `e^x` enclosed by `Englib.Core.Elementary.Exp`;
- a product by its values at the corners (`imul_mem`), a square at the ends or at 0 (`sq_mem`), the
  reciprocal at the ends, on an interval that leaves out 0 (`recip_mem`), the exponential at the
  ends, the sine and cosine by `Englib.Core.NeuralNet.TrigLine`;
- softmax entry `i` as `1 / (1 + e^(−x_i) Σ_{j ≠ i} e^(x_j))`, decreasing in the other entries
  and increasing in `x_i`: each bound takes `x_i` at one end and the others at the other.
The boxes of all the nodes are computed in order (`gBoxes`), and every node's vector lies in its
box (`gRun_mem`).

A property of the outputs (a robustness margin `y_k − y_j`, a weighted sum) is one more affine
node: its bounds are the property's.

## Main definitions

* `NeuralNet.GOp.evalR`, `NeuralNet.gEval`: the network over the real numbers.
* `NeuralNet.BoxA`: a real vector in a box of rational arrays.

## Main statements

* `NeuralNet.gEval_mem_gBounds`: **every real input in the box gives an output in the propagated
  box**, if every operation met its conditions.
* `NeuralNet.gEval_mem_of_cells`: the same on a split of the box, for rational inputs.
* `NeuralNet.tanh_eq`: `tanh x = 2 σ(2x) − 1`, how tanh is bounded.
* `NeuralNet.leaky_mem`: the bounds of the leaky ReLU of any slope over an interval.

## Implementation notes

Vectors are arrays, entries read with a default of 0 (`at0`), so that sparse rows read their
inputs in constant time; a box of arrays is stated entry by entry (`BoxA`). An index outside a
vector reads 0 in the vector and in its box alike, and a node that does not exist is empty, so
the theorems need no condition on the indices; the checker refuses malformed graphs for clarity.

## Tags

neural network, convolution, residual network, max pooling, leaky ReLU, sigmoid, softmax,
interval bound propagation

## Summary

- Contents: networks as graphs of sparse affine maps, ReLU, leaky ReLU, sums, max pooling,
  sigmoid, tanh, softmax, products, squares, exponentials, reciprocals, sines and cosines
- Results: **every input in a box gives an output within the computed bounds**
-/

@[expose] public section

noncomputable section

namespace Englib

namespace NeuralNet

open Finset

/-! ### The network over the real numbers -/

/-- A sparse row of rational weights times a real vector. -/
def sdotR (row : Array (ℕ × ℚ)) (x : Array ℝ) : ℝ :=
  row.foldl (fun s p => s + (p.2 : ℝ) * at0 x p.1) 0

/-- The leaky rectified linear unit of slope `a`, on the reals. -/
def leakyRR (a : ℚ) (x : ℝ) : ℝ := if 0 ≤ x then x else a * x

/-- The maximum of a real vector over a group of indices (0 for an empty group). -/
def gmaxR (x : Array ℝ) (g : Array ℕ) : ℝ :=
  match g.toList with
  | [] => 0
  | j :: js => js.foldl (fun m k => max m (at0 x k)) (at0 x j)

/-- The logistic sigmoid `1 / (1 + e^(−x))`. -/
def sigR (x : ℝ) : ℝ := 1 / (1 + Real.exp (-x))

/-- The softmax of a real vector: entry `i` is `e^(x_i) / Σ_j e^(x_j)`. -/
def softR (x : Array ℝ) : Array ℝ :=
  (Array.range x.size).map fun i => Real.exp (at0 x i) / ∑ j ∈ range x.size, Real.exp (at0 x j)

/-- The vector of node `i`, the empty vector if there is none. -/
def node (vals : Array (Array ℝ)) (i : ℕ) : Array ℝ := vals.getD i #[]

/-- **The meaning of an operation**: its output, over the real numbers, from the vectors of the
nodes before it. -/
def GOp.evalR (vals : Array (Array ℝ)) : GOp → Array ℝ
  | .affine s rows b =>
    Array.zipWith (fun row (bi : ℚ) => (bi : ℝ) + sdotR row (node vals s)) rows b
  | .relu s => (node vals s).map (max 0)
  | .leaky s a => (node vals s).map (leakyRR a)
  | .add a b => Array.zipWith (· + ·) (node vals a) (node vals b)
  | .maxpool s groups => groups.map (gmaxR (node vals s))
  | .sigmoid s => (node vals s).map sigR
  | .tanh s => (node vals s).map Real.tanh
  | .softmax s => softR (node vals s)
  | .softrows s n => ofRows n (node vals s).size fun k => softR (rowAt n (node vals s) k)
  | .mul a b => Array.zipWith (· * ·) (node vals a) (node vals b)
  | .square s => (node vals s).map fun x => x * x
  | .exp s => (node vals s).map Real.exp
  | .recip s => (node vals s).map (1 / ·)
  | .sin s => (node vals s).map Real.sin
  | .cos s => (node vals s).map Real.cos

/-- The vectors of all the nodes: the input, then each operation in turn. -/
def gRun (ops : List GOp) (x : Array ℝ) : Array (Array ℝ) :=
  ops.foldl (fun vals op => vals.push (op.evalR vals)) #[x]

/-- The output of a network graph: the vector of its last node. -/
def gEval (ops : List GOp) (x : Array ℝ) : Array ℝ := node (gRun ops x) ops.length

/-- The real vector `x` lies in the box `[l, u]` of rational arrays: the same sizes, and every
entry between. -/
def BoxA (l u : Array ℚ) (x : Array ℝ) : Prop :=
  l.size = x.size ∧ u.size = x.size ∧
    ∀ j, ((at0 l j : ℚ) : ℝ) ≤ at0 x j ∧ at0 x j ≤ ((at0 u j : ℚ) : ℝ)

/-! ### Entries of arrays -/

lemma at0_eq {α : Type} [Zero α] (x : Array α) (j : ℕ) :
    at0 x j = if h : j < x.size then x[j] else 0 := by
  unfold at0
  rw [Array.getD_eq_getD_getElem?]
  split_ifs with h
  · simp [h]
  · simp [Array.getElem?_eq_none (by omega : x.size ≤ j)]

lemma at0_map {α β : Type} [Zero α] [Zero β] (f : α → β) (x : Array α) (j : ℕ) :
    at0 (x.map f) j = if j < x.size then f (at0 x j) else 0 := by
  rw [at0_eq, at0_eq]
  by_cases h : j < x.size <;> simp [h]

lemma at0_map' {α β : Type} [Zero β] (f : α → β) (x : Array α) (j : ℕ) :
    at0 (x.map f) j = if h : j < x.size then f x[j] else 0 := by
  rw [at0_eq]
  by_cases h : j < x.size <;> simp [h]

lemma at0_rangeMap {β : Type} [Zero β] (n : ℕ) (f : ℕ → β) (j : ℕ) :
    at0 ((Array.range n).map f) j = if j < n then f j else 0 := by
  rw [at0_eq]
  by_cases h : j < n <;> simp [h]

lemma at0_zipWith {α β γ : Type} [Zero γ] (f : α → β → γ) (a : Array α) (b : Array β) (j : ℕ) :
    at0 (Array.zipWith f a b) j = if h : j < a.size ∧ j < b.size then f a[j] b[j] else 0 := by
  rw [at0_eq]
  split_ifs with h1 h2 h2
  · simp
  · simp [Array.size_zipWith] at h1; omega
  · simp [Array.size_zipWith] at h1; omega
  · rfl

lemma at0_zipWith' {γ : Type} [Zero γ] (f : γ → γ → γ) (a b : Array γ) (j : ℕ) :
    at0 (Array.zipWith f a b) j = if j < a.size ∧ j < b.size then f (at0 a j) (at0 b j) else 0 := by
  rw [at0_zipWith]
  split_ifs with h
  · rw [at0_eq a, at0_eq b, dite_eq_left_of_eq_true (eq_true h.1),
      dite_eq_left_of_eq_true (eq_true h.2)]
  · rfl

/-! ### Each operation keeps a vector in its box -/

/-- A map entry by entry whose bounds `fq lo hi`, `gq lo hi` hold for every point of `[lo, hi]`
keeps a vector in the box of those bounds. -/
lemma box_map2 {fq gq : ℚ → ℚ → ℚ} {fr : ℝ → ℝ}
    (hb : ∀ (a b : ℚ) (x : ℝ), (a : ℝ) ≤ x → x ≤ b → (fq a b : ℝ) ≤ fr x ∧ fr x ≤ (gq a b : ℝ))
    {l u : Array ℚ} {x : Array ℝ} (h : BoxA l u x) :
    BoxA (Array.zipWith fq l u) (Array.zipWith gq l u) (x.map fr) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [h1, h2], by simp [h1, h2], fun j => ?_⟩
  rw [at0_zipWith', at0_zipWith', at0_map, h1, h2]
  by_cases hj : j < x.size
  · simp only [hj, and_self, ↓reduceIte]
    exact hb _ _ _ (h3 j).1 (h3 j).2
  · simp [hj]

/-- A map entry by entry, bounded below by `fq` and above by `gq`, keeps a vector in the mapped
box. -/
lemma box_map {fq gq : ℚ → ℚ} {fr : ℝ → ℝ}
    (hlo : ∀ (a : ℚ) (x : ℝ), (a : ℝ) ≤ x → (fq a : ℝ) ≤ fr x)
    (hhi : ∀ (b : ℚ) (x : ℝ), x ≤ b → fr x ≤ (gq b : ℝ)) {l u : Array ℚ} {x : Array ℝ}
    (h : BoxA l u x) : BoxA (l.map fq) (u.map gq) (x.map fr) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [h1], by simp [h2], fun j => ?_⟩
  rw [at0_map, at0_map, at0_map, h1, h2]
  split_ifs
  · exact ⟨hlo _ _ (h3 j).1, hhi _ _ (h3 j).2⟩
  · simp

/-- A sum of two vectors lies in the sum of their boxes. -/
lemma box_add {la ua lb ub : Array ℚ} {xa xb : Array ℝ} (ha : BoxA la ua xa)
    (hb : BoxA lb ub xb) :
    BoxA (Array.zipWith (· + ·) la lb) (Array.zipWith (· + ·) ua ub)
      (Array.zipWith (· + ·) xa xb) := by
  obtain ⟨a1, a2, a3⟩ := ha
  obtain ⟨b1, b2, b3⟩ := hb
  refine ⟨by simp [a1, b1], by simp [a2, b2], fun j => ?_⟩
  rw [at0_zipWith', at0_zipWith', at0_zipWith']
  simp only [a1, a2, b1, b2]
  split_ifs
  · push_cast
    constructor <;> linarith [(a3 j).1, (a3 j).2, (b3 j).1, (b3 j).2]
  · simp

/-- A sparse row times a vector of the box lies between `sdotLo` and `sdotHi`. -/
lemma sdot_mem {l u : Array ℚ} {x : Array ℝ}
    (h : ∀ j, ((at0 l j : ℚ) : ℝ) ≤ at0 x j ∧ at0 x j ≤ ((at0 u j : ℚ) : ℝ)) (row : Array (ℕ × ℚ)) :
    (sdotLo row l u : ℝ) ≤ sdotR row x ∧ sdotR row x ≤ (sdotHi row l u : ℝ) := by
  unfold sdotLo sdotR sdotHi
  rw [← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList]
  suffices key : ∀ (ps : List (ℕ × ℚ)) (a : ℚ) (s : ℝ) (c : ℚ), (a : ℝ) ≤ s → s ≤ c →
      ((ps.foldl (fun s p => s + (if 0 ≤ p.2 then p.2 * at0 l p.1 else p.2 * at0 u p.1)) a :
        ℚ) : ℝ) ≤ ps.foldl (fun s p => s + (p.2 : ℝ) * at0 x p.1) s ∧
      ps.foldl (fun s p => s + (p.2 : ℝ) * at0 x p.1) s ≤
        ((ps.foldl (fun s p => s + (if 0 ≤ p.2 then p.2 * at0 u p.1 else p.2 * at0 l p.1)) c :
          ℚ) : ℝ) from key _ 0 0 0 (by simp) (by simp)
  intro ps
  induction ps with
  | nil => intro a s c h1 h2; exact ⟨h1, h2⟩
  | cons p ps ih =>
    intro a s c h1 h2
    simp only [List.foldl_cons]
    obtain ⟨hl, hu⟩ := h p.1
    apply ih
    · split_ifs with hw
      · have hw' : (0 : ℝ) ≤ p.2 := by exact_mod_cast hw
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left hl hw']
      · have hw' : (p.2 : ℝ) < 0 := by push Not at hw; exact_mod_cast hw
        push_cast
        nlinarith [mul_le_mul_of_nonpos_left hu hw'.le]
    · split_ifs with hw
      · have hw' : (0 : ℝ) ≤ p.2 := by exact_mod_cast hw
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left hu hw']
      · have hw' : (p.2 : ℝ) < 0 := by push Not at hw; exact_mod_cast hw
        push_cast
        nlinarith [mul_le_mul_of_nonpos_left hl hw'.le]

/-- An affine map with sparse rows keeps a vector of the box in the propagated box. -/
lemma box_affine (rows : Array (Array (ℕ × ℚ))) (b : Array ℚ) {l u : Array ℚ} {x : Array ℝ}
    (h : BoxA l u x) :
    BoxA (Array.zipWith (fun row bi => bi + sdotLo row l u) rows b)
      (Array.zipWith (fun row bi => bi + sdotHi row l u) rows b)
      (Array.zipWith (fun row (bi : ℚ) => (bi : ℝ) + sdotR row x) rows b) := by
  refine ⟨by simp, by simp, fun j => ?_⟩
  rw [at0_zipWith, at0_zipWith, at0_zipWith]
  split_ifs with hj
  · obtain ⟨c1, c2⟩ := sdot_mem h.2.2 rows[j]
    push_cast
    constructor <;> linarith
  · simp

/-- The maximum over a group grows with the vector (a rational vector below a real one). -/
lemma gmax_le_gmaxR {l : Array ℚ} {x : Array ℝ} (h : ∀ j, ((at0 l j : ℚ) : ℝ) ≤ at0 x j)
    (g : Array ℕ) : (gmax l g : ℝ) ≤ gmaxR x g := by
  unfold gmax gmaxR
  rcases g.toList with _ | ⟨j, js⟩
  · simp
  · suffices key : ∀ (ks : List ℕ) (a : ℚ) (b : ℝ), (a : ℝ) ≤ b →
        ((ks.foldl (fun m k => max m (at0 l k)) a : ℚ) : ℝ) ≤
          ks.foldl (fun m k => max m (at0 x k)) b from key js _ _ (h j)
    intro ks
    induction ks with
    | nil => intro a b hab; exact hab
    | cons k ks ih =>
      intro a b hab
      exact ih _ _ (by push_cast; exact max_le_max hab (h k))

/-- The maximum over a group grows with the vector (a real vector below a rational one). -/
lemma gmaxR_le_gmax {u : Array ℚ} {x : Array ℝ} (h : ∀ j, at0 x j ≤ ((at0 u j : ℚ) : ℝ))
    (g : Array ℕ) : gmaxR x g ≤ (gmax u g : ℝ) := by
  unfold gmax gmaxR
  rcases g.toList with _ | ⟨j, js⟩
  · simp
  · suffices key : ∀ (ks : List ℕ) (a : ℝ) (b : ℚ), a ≤ (b : ℝ) →
        ks.foldl (fun m k => max m (at0 x k)) a ≤
          ((ks.foldl (fun m k => max m (at0 u k)) b : ℚ) : ℝ) from key js _ _ (h j)
    intro ks
    induction ks with
    | nil => intro a b hab; exact hab
    | cons k ks ih =>
      intro a b hab
      exact ih _ _ (by push_cast; exact max_le_max hab (h k))

/-- Max pooling keeps a vector of the box in the propagated box. -/
lemma box_maxpool (groups : Array (Array ℕ)) {l u : Array ℚ} {x : Array ℝ} (h : BoxA l u x) :
    BoxA (groups.map (gmax l)) (groups.map (gmax u)) (groups.map (gmaxR x)) := by
  refine ⟨by simp, by simp, fun j => ?_⟩
  rw [at0_map', at0_map', at0_map']
  split_ifs
  · exact ⟨gmax_le_gmaxR (fun k => (h.2.2 k).1) _, gmaxR_le_gmax (fun k => (h.2.2 k).2) _⟩
  · simp

/-- The leaky ReLU on the rationals is the one on the reals. -/
lemma leakyR_cast (a q : ℚ) : (leakyR a q : ℝ) = leakyRR a q := by
  unfold leakyR leakyRR
  by_cases h : 0 ≤ q
  · have h' : (0 : ℝ) ≤ q := by exact_mod_cast h
    simp [h, h']
  · have h' : ¬ (0 : ℝ) ≤ q := by exact_mod_cast h
    simp [h, h']

/-- The leaky ReLU of a slope at least 0 is monotone. -/
lemma leakyRR_mono {a : ℚ} (ha : 0 ≤ a) (s t : ℝ) (h : s ≤ t) : leakyRR a s ≤ leakyRR a t := by
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  unfold leakyRR
  split_ifs with h1 h2 h2
  · exact h
  · linarith
  · nlinarith
  · exact mul_le_mul_of_nonneg_left h ha'

/-- **The leaky ReLU of any slope stays within `leakyLo`, `leakyHi`** on `[lo, hi]`: for
`a ≥ 0` by monotonicity, for `a < 0` because it is at least 0 and largest at an end. -/
theorem leaky_mem {a lo hi : ℚ} {x : ℝ} (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ hi) :
    (leakyLo a lo hi : ℝ) ≤ leakyRR a x ∧ leakyRR a x ≤ (leakyHi a lo hi : ℝ) := by
  unfold leakyLo leakyHi
  by_cases ha : 0 ≤ a
  · simp only [ha, ↓reduceIte, leakyR_cast]
    exact ⟨leakyRR_mono ha _ _ h1, leakyRR_mono ha _ _ h2⟩
  have ha' : (a : ℝ) < 0 := by exact_mod_cast lt_of_not_ge ha
  simp only [ha, ↓reduceIte]
  push_cast [leakyR_cast]
  unfold leakyRR
  constructor
  · split_ifs <;> push_cast at * <;> nlinarith
  · split_ifs <;>
      first
      | exact le_max_of_le_right (by linarith)
      | exact le_max_of_le_left (by nlinarith)

lemma le_expUp (q : ℚ) : Real.exp q ≤ (expUp q : ℝ) := ExpInt.le_expHi q

lemma expDn_le (q : ℚ) : (expDn q : ℝ) ≤ Real.exp q := ExpInt.expLo_le q

lemma expDn_nonneg (q : ℚ) : (0 : ℝ) ≤ expDn q := by exact_mod_cast ExpInt.expLo_nonneg q

/-- `sigLo a` lies below the sigmoid of every `x ≥ a`. -/
lemma sigLo_le {a : ℚ} {x : ℝ} (h : (a : ℝ) ≤ x) : (sigLo a : ℝ) ≤ sigR x := by
  unfold sigLo sigR
  have e1 : Real.exp (-x) ≤ Real.exp ((-a : ℚ) : ℝ) :=
    Real.exp_le_exp.2 (by rw [Rat.cast_neg]; linarith)
  have e2 := le_expUp (-a)
  push_cast
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- `sigHi b` lies above the sigmoid of every `x ≤ b`. -/
lemma le_sigHi {b : ℚ} {x : ℝ} (h : x ≤ b) : sigR x ≤ (sigHi b : ℝ) := by
  unfold sigHi sigR
  have e1 : Real.exp ((-b : ℚ) : ℝ) ≤ Real.exp (-x) :=
    Real.exp_le_exp.2 (by rw [Rat.cast_neg]; linarith)
  have e2 := expDn_le (-b)
  have e3 := expDn_nonneg (-b)
  push_cast
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- **`tanh x = 2 σ(2x) − 1`**: how tanh is bounded through the sigmoid. -/
theorem tanh_eq (x : ℝ) : Real.tanh x = 2 * sigR (2 * x) - 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  unfold sigR
  have e : Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]; ring_nf
  have hab : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have p1 := Real.exp_pos x
  have p2 := Real.exp_pos (-x)
  rw [e]
  field_simp
  linear_combination (2 * Real.exp (-x)) * hab

/-- `rsum` is the sum over `range n`. -/
lemma rsum_cast (n : ℕ) (f : ℕ → ℚ) : (rsum n f : ℝ) = ∑ j ∈ range n, (f j : ℝ) := by
  unfold rsum
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, sum_range_succ]
    push_cast
    rw [ih]

/-- Softmax entry `i` as `1 / (1 + e^(−x_i) Σ_{j ≠ i} e^(x_j))`. -/
lemma soft_eq (e : ℕ → ℝ) (he : ∀ j, 0 < e j) (n i : ℕ) (hi : i < n) (y : ℝ)
    (hy : y * e i = 1) :
    e i / ∑ j ∈ range n, e j = 1 / (1 + y * (∑ j ∈ range n, e j - e i)) := by
  have hS : 0 < ∑ j ∈ range n, e j :=
    sum_pos (fun j _ => he j) ⟨i, mem_range.2 hi⟩
  have h1 : 1 + y * (∑ j ∈ range n, e j - e i) = y * ∑ j ∈ range n, e j := by
    linear_combination -1 * hy
  rw [h1]
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy
  field_simp
  linear_combination hy

/-- The lower ends of the softmax: entry `i` of `softLo` lies below entry `i` of the softmax. -/
lemma softLo_le {l u : Array ℚ} {x : Array ℝ} (h : BoxA l u x) (i : ℕ) (hi : i < x.size) :
    ((1 / (1 + expUp (-at0 l i) *
      (rsum x.size (fun j => expUp (at0 u j)) - expUp (at0 u i))) : ℚ) :
      ℝ) ≤ Real.exp (at0 x i) / ∑ j ∈ range x.size, Real.exp (at0 x j) := by
  set n := x.size
  have hb := h.2.2
  rw [soft_eq (fun j => Real.exp (at0 x j)) (fun _ => Real.exp_pos _) n i hi
    (Real.exp (-at0 x i)) (by rw [← Real.exp_add]; simp)]
  push_cast
  rw [rsum_cast]
  set S := ∑ j ∈ range n, Real.exp (at0 x j)
  set SU := ∑ j ∈ range n, (expUp (at0 u j) : ℝ)
  have A1 : 0 ≤ Real.exp (-at0 x i) := (Real.exp_pos _).le
  have A2 : Real.exp (-at0 x i) ≤ (expUp (-at0 l i) : ℝ) := by
    refine le_trans (Real.exp_le_exp.2 ?_) (le_expUp _)
    rw [Rat.cast_neg]; linarith [(hb i).1]
  have B1 : 0 ≤ S - Real.exp (at0 x i) := by
    have := single_le_sum (f := fun j => Real.exp (at0 x j)) (fun j _ => (Real.exp_pos _).le)
      (mem_range.2 hi)
    linarith
  have B2 : S - Real.exp (at0 x i) ≤ SU - (expUp (at0 u i) : ℝ) := by
    have hg : ∀ j, 0 ≤ (expUp (at0 u j) : ℝ) - Real.exp (at0 x j) := fun j => by
      linarith [le_expUp (at0 u j), Real.exp_le_exp.2 (hb j).2]
    have := single_le_sum (f := fun j => (expUp (at0 u j) : ℝ) - Real.exp (at0 x j))
      (fun j _ => hg j) (mem_range.2 hi)
    rw [sum_sub_distrib] at this
    linarith
  have P := mul_le_mul A2 B2 B1 (le_trans A1 A2)
  have Q : 0 ≤ Real.exp (-at0 x i) * (S - Real.exp (at0 x i)) := mul_nonneg A1 B1
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- The upper ends of the softmax: entry `i` of the softmax lies below entry `i` of `softHi`. -/
lemma le_softHi {l u : Array ℚ} {x : Array ℝ} (h : BoxA l u x) (i : ℕ) (hi : i < x.size) :
    Real.exp (at0 x i) / ∑ j ∈ range x.size, Real.exp (at0 x j) ≤
      (((if 0 < 1 + expDn (-at0 u i) *
          (rsum x.size (fun j => expDn (at0 l j)) - expDn (at0 l i))
        then 1 / (1 + expDn (-at0 u i) *
          (rsum x.size (fun j => expDn (at0 l j)) - expDn (at0 l i))) else 1) : ℚ) : ℝ) := by
  set n := x.size
  have hb := h.2.2
  rw [soft_eq (fun j => Real.exp (at0 x j)) (fun _ => Real.exp_pos _) n i hi
    (Real.exp (-at0 x i)) (by rw [← Real.exp_add]; simp)]
  set S := ∑ j ∈ range n, Real.exp (at0 x j)
  have A1 : (0 : ℝ) ≤ expDn (-at0 u i) := expDn_nonneg _
  have A2 : (expDn (-at0 u i) : ℝ) ≤ Real.exp (-at0 x i) := by
    refine le_trans (expDn_le _) (Real.exp_le_exp.2 ?_)
    rw [Rat.cast_neg]; linarith [(hb i).2]
  have B1 : (0 : ℝ) ≤ (rsum n fun j => expDn (at0 l j) : ℚ) - (expDn (at0 l i) : ℝ) := by
    rw [rsum_cast]
    have := single_le_sum (f := fun j => (expDn (at0 l j) : ℝ)) (fun j _ => expDn_nonneg _)
      (mem_range.2 hi)
    linarith
  have B2 : ((rsum n fun j => expDn (at0 l j) : ℚ) : ℝ) - (expDn (at0 l i) : ℝ) ≤
      S - Real.exp (at0 x i) := by
    rw [rsum_cast]
    have hg : ∀ j, 0 ≤ Real.exp (at0 x j) - (expDn (at0 l j) : ℝ) := fun j => by
      linarith [expDn_le (at0 l j), Real.exp_le_exp.2 (hb j).1]
    have := single_le_sum (f := fun j => Real.exp (at0 x j) - (expDn (at0 l j) : ℝ))
      (fun j _ => hg j) (mem_range.2 hi)
    rw [sum_sub_distrib] at this
    linarith
  have P := mul_le_mul A2 B2 B1 (le_trans A1 A2)
  have Q : 0 ≤ Real.exp (-at0 x i) * (S - Real.exp (at0 x i)) := by
    have := mul_nonneg A1 B1; linarith
  split_ifs with hD
  · have hD' : (0 : ℝ) < 1 + (expDn (-at0 u i) : ℝ) *
        (((rsum n fun j => expDn (at0 l j) : ℚ) : ℝ) - (expDn (at0 l i) : ℝ)) := by
      exact_mod_cast hD
    push_cast
    exact one_div_le_one_div_of_le hD' (by linarith)
  · push_cast
    rw [div_le_one (by linarith)]
    linarith

/-- The softmax keeps a vector of the box in the propagated box. -/
lemma box_softmax {l u : Array ℚ} {x : Array ℝ} (h : BoxA l u x) :
    BoxA (softLo l u) (softHi l u) (softR x) := by
  have hl := h.1
  refine ⟨by simp [softLo, softR, hl], by simp [softHi, softR, hl], fun j => ?_⟩
  simp only [softLo, softHi, softR, at0_rangeMap, hl]
  by_cases hj : j < x.size
  · simp only [hj, ↓reduceIte]
    exact ⟨softLo_le h j hj, le_softHi h j hj⟩
  · simp [hj]

/-- A row of a vector of the box lies in the same row of the box. -/
lemma box_rowAt (n k : ℕ) {l u : Array ℚ} {x : Array ℝ} (h : BoxA l u x) :
    BoxA (rowAt n l k) (rowAt n u k) (rowAt n x k) := by
  refine ⟨by simp [rowAt], by simp [rowAt], fun j => ?_⟩
  simp only [rowAt, at0_rangeMap]
  split_ifs
  · exact h.2.2 _
  · simp

lemma ofRows_size {α : Type} [Zero α] (n m : ℕ) (row : ℕ → Array α) :
    (ofRows n m row).size = m := by simp [ofRows]

/-- Entry `i` of a vector made of rows. -/
lemma at0_ofRows {α : Type} [Zero α] (n m : ℕ) (row : ℕ → Array α) (i : ℕ) :
    at0 (ofRows n m row) i = if i < m then at0 (row (i / n)) (i % n) else 0 := by
  simp only [ofRows, at0_rangeMap]
  by_cases hi : i < m
  · have : i / n < m / n + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right hi.le)
    simp [hi, Array.getD_eq_getD_getElem?, this]
  · simp [hi]

/-- A vector made of rows, each in its box, lies in the box made of these. -/
lemma box_ofRows (n m : ℕ) {l u : ℕ → Array ℚ} {x : ℕ → Array ℝ}
    (h : ∀ k, BoxA (l k) (u k) (x k)) :
    BoxA (ofRows n m l) (ofRows n m u) (ofRows n m x) := by
  refine ⟨by simp only [ofRows_size], by simp only [ofRows_size], fun j => ?_⟩
  simp only [at0_ofRows]
  split_ifs
  · exact (h _).2.2 _
  · simp

/-- A product of two numbers of two intervals is between the least and the greatest of the four
products of the ends. -/
lemma imul_mem {a b c d : ℚ} {t s : ℝ} (ht1 : (a : ℝ) ≤ t) (ht2 : t ≤ b) (hs1 : (c : ℝ) ≤ s)
    (hs2 : s ≤ d) : (imulLo a b c d : ℝ) ≤ t * s ∧ t * s ≤ (imulHi a b c d : ℝ) := by
  unfold imulLo imulHi
  push_cast
  have ha1 : min ((a : ℝ) * c) (a * d) ≤ a * s := by
    rcases le_total 0 (a : ℝ) with h | h
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith)
  have hb1 : min ((b : ℝ) * c) (b * d) ≤ b * s := by
    rcases le_total 0 (b : ℝ) with h | h
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith)
  have ha2 : (a : ℝ) * s ≤ max ((a : ℝ) * c) (a * d) := by
    rcases le_total 0 (a : ℝ) with h | h
    · exact (by nlinarith : (a : ℝ) * s ≤ a * d).trans (le_max_right _ _)
    · exact (by nlinarith : (a : ℝ) * s ≤ a * c).trans (le_max_left _ _)
  have hb2 : (b : ℝ) * s ≤ max ((b : ℝ) * c) (b * d) := by
    rcases le_total 0 (b : ℝ) with h | h
    · exact (by nlinarith : (b : ℝ) * s ≤ b * d).trans (le_max_right _ _)
    · exact (by nlinarith : (b : ℝ) * s ≤ b * c).trans (le_max_left _ _)
  have h1 : min ((a : ℝ) * s) (b * s) ≤ t * s := by
    rcases le_total 0 s with h | h
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith)
  have h2 : t * s ≤ max ((a : ℝ) * s) (b * s) := by
    rcases le_total 0 s with h | h
    · exact (by nlinarith : t * s ≤ b * s).trans (le_max_right _ _)
    · exact (by nlinarith : t * s ≤ a * s).trans (le_max_left _ _)
  exact ⟨(min_le_min ha1 hb1).trans h1, h2.trans (max_le_max ha2 hb2)⟩

/-- The square of a number of an interval is between `sqLo` and `sqHi`. -/
lemma sq_mem {lo hi : ℚ} {x : ℝ} (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ hi) :
    (sqLo lo hi : ℝ) ≤ x * x ∧ x * x ≤ (sqHi lo hi : ℝ) := by
  unfold sqLo sqHi
  constructor
  · split_ifs with h h'
    · have : (0 : ℝ) ≤ lo := by exact_mod_cast h
      push_cast; nlinarith
    · have : (hi : ℝ) ≤ 0 := by exact_mod_cast h'
      push_cast; nlinarith
    · push_cast; exact mul_self_nonneg x
  · push_cast
    rcases le_total 0 x with h | h
    · exact le_max_of_le_right (by nlinarith)
    · exact le_max_of_le_left (by nlinarith)

/-- The reciprocal of a number of an interval that leaves out 0 is between those of its ends. -/
lemma recip_mem {lo hi : ℚ} (h0 : noZero lo hi = true) {x : ℝ} (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ hi) :
    ((1 / hi : ℚ) : ℝ) ≤ 1 / x ∧ 1 / x ≤ ((1 / lo : ℚ) : ℝ) := by
  simp only [noZero, Bool.or_eq_true, decide_eq_true_eq] at h0
  push_cast
  rcases h0 with h | h
  · have hl : (0 : ℝ) < lo := by exact_mod_cast h
    exact ⟨one_div_le_one_div_of_le (hl.trans_le h1) h2, one_div_le_one_div_of_le hl h1⟩
  · have hh : (hi : ℝ) < 0 := by exact_mod_cast h
    exact ⟨one_div_le_one_div_of_neg_of_le hh h2,
      one_div_le_one_div_of_neg_of_le (h2.trans_lt hh) h1⟩

/-- The condition of a reciprocal, entry by entry. -/
lemma noZero_of_ok {s : ℕ} {bs : Array (Array ℚ × Array ℚ)}
    (hok : (GOp.recip s).ok bs = true) (j : ℕ) (h1 : j < (nodeB bs s).1.size)
    (h2 : j < (nodeB bs s).2.size) :
    noZero (at0 (nodeB bs s).1 j) (at0 (nodeB bs s).2 j) = true := by
  simp only [GOp.ok, Array.all_eq_true, id_eq] at hok
  have := hok j (by simp; omega)
  simpa [at0_eq, h1, h2] using this

/-- **One operation**: if every node before it lies in its box, its output lies in the
propagated box. -/
theorem GOp.box_mem (op : GOp) {vals : Array (Array ℝ)} {bs : Array (Array ℚ × Array ℚ)}
    (h : ∀ i ∈ reads op, BoxA (nodeB bs i).1 (nodeB bs i).2 (node vals i)) (hok : op.ok bs = true) :
    BoxA (op.box bs).1 (op.box bs).2 (op.evalR vals) := by
  cases op with
  | affine s rows b => exact box_affine rows b (h s (by simp [reads]))
  | relu s =>
    exact box_map (fun a x hax => by push_cast; exact max_le_max le_rfl hax)
      (fun b x hbx => by push_cast; exact max_le_max le_rfl hbx) (h s (by simp [reads]))
  | leaky s a => exact box_map2 (fun lo hi x h1 h2 => leaky_mem h1 h2) (h s (by simp [reads]))
  | add a b => exact box_add (h a (by simp [reads])) (h b (by simp [reads]))
  | maxpool s groups => exact box_maxpool groups (h s (by simp [reads]))
  | sigmoid s =>
    exact box_map (fun _ _ hax => sigLo_le hax) (fun _ _ hbx => le_sigHi hbx)
      (h s (by simp [reads]))
  | tanh s =>
    refine box_map (fun a x hax => ?_) (fun b x hbx => ?_) (h s (by simp [reads]))
    · have := sigLo_le (a := 2 * a) (x := 2 * x) (by push_cast; linarith)
      rw [tanh_eq]; push_cast; linarith
    · have := le_sigHi (b := 2 * b) (x := 2 * x) (by push_cast; linarith)
      rw [tanh_eq]; push_cast; linarith
  | softmax s => exact box_softmax (h s (by simp [reads]))
  | softrows s n =>
    have hs := h s (by simp [reads])
    simp only [GOp.box, GOp.evalR]
    rw [hs.1]
    exact box_ofRows _ _ fun k => box_softmax (box_rowAt n k hs)
  | mul a b =>
    obtain ⟨a1, a2, a3⟩ := h a (by simp [reads])
    obtain ⟨b1, b2, b3⟩ := h b (by simp [reads])
    refine ⟨by simp [GOp.box, GOp.evalR, a1, b1], by simp [GOp.box, GOp.evalR, a1, b1],
      fun j => ?_⟩
    simp only [GOp.box, GOp.evalR, at0_rangeMap, at0_zipWith', a1, b1, lt_min_iff]
    split_ifs
    · exact imul_mem (a3 j).1 (a3 j).2 (b3 j).1 (b3 j).2
    · simp
  | square s => exact box_map2 (fun lo hi x h1 h2 => sq_mem h1 h2) (h s (by simp [reads]))
  | exp s =>
    exact box_map (fun _ _ hx => (expDn_le _).trans (Real.exp_le_exp.2 hx))
      (fun _ _ hx => (Real.exp_le_exp.2 hx).trans (le_expUp _)) (h s (by simp [reads]))
  | recip s =>
    obtain ⟨h1, h2, h3⟩ := h s (by simp [reads])
    refine ⟨by simp [GOp.box, GOp.evalR, h2], by simp [GOp.box, GOp.evalR, h1], fun j => ?_⟩
    simp only [GOp.box, GOp.evalR, at0_map, h1, h2]
    split_ifs with hj
    · refine recip_mem (noZero_of_ok hok j (by omega) (by omega)) (h3 j).1 (h3 j).2
    · simp
  | sin s => exact box_map2 (fun lo hi x h1 h2 => TrigLine.sin_mem h1 h2) (h s (by simp [reads]))
  | cos s => exact box_map2 (fun lo hi x h1 h2 => TrigLine.cos_mem h1 h2) (h s (by simp [reads]))

/-- The empty vector lies in the empty box. -/
lemma boxA_empty : BoxA #[] #[] #[] := ⟨rfl, rfl, fun _ => by simp [at0]⟩

/-- One step of the runs: pushing an operation's output and its box keeps every node in its
box. -/
lemma push_mem (op : GOp) {vals : Array (Array ℝ)} {bs : Array (Array ℚ × Array ℚ)}
    (hs : vals.size = bs.size) (h : ∀ i, BoxA (nodeB bs i).1 (nodeB bs i).2 (node vals i))
    (hok : op.ok bs = true) (i : ℕ) :
    BoxA (nodeB (bs.push (op.box bs)) i).1 (nodeB (bs.push (op.box bs)) i).2
      (node (vals.push (op.evalR vals)) i) := by
  unfold nodeB node
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_push,
    Array.getElem?_push]
  by_cases hi : i = bs.size
  · subst hi
    simp only [↓reduceIte, hs, Option.getD_some]
    exact op.box_mem (fun i _ => h i) hok
  · have hi' : ¬ i = vals.size := by omega
    simp only [hi, hi', ↓reduceIte]
    have := h i
    unfold nodeB node at this
    rwa [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?] at this

/-- **Every node lies in its box**: along the run of the operations, if every one met its
conditions. -/
theorem gRun_mem : ∀ (ops : List GOp) (vals : Array (Array ℝ))
    (r : Bool × Array (Array ℚ × Array ℚ)), vals.size = r.2.size →
    (∀ i, BoxA (nodeB r.2 i).1 (nodeB r.2 i).2 (node vals i)) →
    (ops.foldl (fun (r : Bool × Array (Array ℚ × Array ℚ)) op =>
      (r.1 && op.ok r.2, r.2.push (op.box r.2))) r).1 = true →
    ∀ i, BoxA (nodeB (ops.foldl (fun (r : Bool × Array (Array ℚ × Array ℚ)) op =>
        (r.1 && op.ok r.2, r.2.push (op.box r.2))) r).2 i).1
      (nodeB (ops.foldl (fun (r : Bool × Array (Array ℚ × Array ℚ)) op =>
        (r.1 && op.ok r.2, r.2.push (op.box r.2))) r).2 i).2
      (node (ops.foldl (fun vals op => vals.push (op.evalR vals)) vals) i)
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

/-- **Every real input in the box gives an output in the propagated box**, if every operation
met its conditions. -/
theorem gEval_mem_gBounds (ops : List GOp) {l u : Array ℚ} {x : Array ℝ} (hx : BoxA l u x)
    (hok : (gBounds ops l u).1 = true) :
    BoxA (gBounds ops l u).2.1 (gBounds ops l u).2.2 (gEval ops x) := by
  have h0 : ∀ i, BoxA (nodeB #[(l, u)] i).1 (nodeB #[(l, u)] i).2 (node #[x] i) := by
    intro i
    rcases i with _ | i
    · exact hx
    · simpa [nodeB, node] using boxA_empty
  exact gRun_mem ops #[x] (true, #[(l, u)]) rfl h0 hok ops.length

/-- A box of lists, entry by entry. -/
lemma inBox_at0 : ∀ {l u x : List ℚ}, InBox l u x →
    l.length = x.length ∧ u.length = x.length ∧
      ∀ j, at0 l.toArray j ≤ at0 x.toArray j ∧ at0 x.toArray j ≤ at0 u.toArray j
  | [], [], [], _ => ⟨rfl, rfl, fun _ => by simp [at0]⟩
  | a :: l, b :: u, c :: x, ⟨h1, h2, h⟩ => by
    obtain ⟨e1, e2, e3⟩ := inBox_at0 h
    refine ⟨by simp [e1], by simp [e2], fun j => ?_⟩
    rcases j with _ | j
    · simp [at0, h1, h2]
    · have := e3 j
      simpa [at0, Array.getD_eq_getD_getElem?] using this

/-- A rational input of a box of lists, as a real vector, lies in the box of arrays. -/
lemma boxA_of_inBox {l u x : List ℚ} (h : InBox l u x) :
    BoxA l.toArray u.toArray (x.toArray.map (fun q : ℚ => (q : ℝ))) := by
  obtain ⟨h1, h2, h3⟩ := inBox_at0 h
  refine ⟨by simp [h1], by simp [h2], fun j => ?_⟩
  rw [at0_map]
  split_ifs with hj
  · exact ⟨by exact_mod_cast (h3 j).1, by exact_mod_cast (h3 j).2⟩
  · simp only [List.size_toArray, not_lt] at hj
    have hl : at0 l.toArray j = 0 := by
      rw [at0_eq]; split_ifs with h'
      · simp only [List.size_toArray] at h'; omega
      · rfl
    have hu : at0 u.toArray j = 0 := by
      rw [at0_eq]; split_ifs with h'
      · simp only [List.size_toArray] at h'; omega
      · rfl
    simp [hl, hu]

/-- Claimed bounds around a box, entry by entry. -/
lemma within_at0 : ∀ {a b A B : List ℚ}, Within a b A B →
    A.length = a.length ∧ B.length = a.length ∧ b.length = a.length ∧
      ∀ j, at0 A.toArray j ≤ at0 a.toArray j ∧ at0 b.toArray j ≤ at0 B.toArray j
  | [], [], [], [], _ => ⟨rfl, rfl, rfl, fun _ => by simp [at0]⟩
  | a :: as, b :: bs, A :: As, B :: Bs, ⟨h1, h2, h⟩ => by
    obtain ⟨e1, e2, e3, e4⟩ := within_at0 h
    refine ⟨by simp [e1], by simp [e2], by simp [e3], fun j => ?_⟩
    rcases j with _ | j
    · simp [at0, h1, h2]
    · have := e4 j
      simpa [at0, Array.getD_eq_getD_getElem?] using this

/-- A vector of a box inside claimed bounds lies within the claimed bounds. -/
lemma boxA_within {a b : Array ℚ} {A B : List ℚ} {y : Array ℝ}
    (hw : Within a.toList b.toList A B) (hy : BoxA a b y) : BoxA A.toArray B.toArray y := by
  obtain ⟨e1, e2, e3, e4⟩ := within_at0 hw
  obtain ⟨y1, y2, y3⟩ := hy
  simp only [Array.length_toList] at e1 e2 e3
  refine ⟨by simp [e1, y1], by simp [e2, y1], fun j => ?_⟩
  have := e4 j
  simp only [Array.toArray_toList] at this
  exact ⟨le_trans (by exact_mod_cast this.1) (y3 j).1,
    le_trans (y3 j).2 (by exact_mod_cast this.2)⟩

/-- **Bounds by cells**: if every cell passes its checks and its propagated box lies inside
`[A, B]`, every rational input in the box `[l, u]` gives an output in `[A, B]`. -/
theorem gEval_mem_of_cells (ops : List GOp) {l u A B : List ℚ} {ks : List ℕ}
    (hlen : ks.length = l.length) (hk : ∀ k ∈ ks, 0 < k)
    (h : ∀ c ∈ cells l u ks, (gBounds ops c.1.toArray c.2.toArray).1 = true ∧
      Within (gBounds ops c.1.toArray c.2.toArray).2.1.toList
        (gBounds ops c.1.toArray c.2.toArray).2.2.toList A B)
    {x : List ℚ} (hx : InBox l u x) :
    BoxA A.toArray B.toArray (gEval ops (x.toArray.map (fun q : ℚ => (q : ℝ)))) := by
  obtain ⟨c, hc, hcx⟩ := exists_cell hlen hk hx
  exact boxA_within (h c hc).2 (gEval_mem_gBounds ops (boxA_of_inBox hcx) (h c hc).1)

end NeuralNet

end Englib
