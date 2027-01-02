/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Optimization.LeastSquares.Defs
public import Englib.Core.Linear.SparseSolve

/-!
# Least-squares adjustment with a bound on the error

Redundant measures `aₖ · x ≈ bₖ`, each with a weight `wₖ`, are reconciled by the `x` that makes
`Σ wₖ (aₖ · x − bₖ)²` least. That `x` solves the normal equations `N x = f`, with `N = Aᵀ W A`
and `f = Aᵀ W b`. A solver's answer is checked by its residual, through a factor that shows how
stiff `N` is (`Englib.Core.Linear.SparseSolve`).

For independent measures of variance `σ² / wₖ`, a derived quantity `c · x` is a weighted sum of
the values read, with the variance `σ² c · z`, where `N z = c`.

## Summary

- Contents: weighted least-squares adjustment of redundant linear measures, checked exactly
- Results: **the normal equations give the minimiser; the variance of a derived quantity**

## Main definitions

* `LeastSquares.Measure`, `LeastSquares.matrix`, `LeastSquares.rhs`: the measures and their
  normal equations.
* `LeastSquares.cost`: the weighted sum of squares.

## Main statements

* `LeastSquares.cost_eq`: `cost y = cost x + Σ w (a · (y − x))²` when `x` solves the normal
  equations, so **`x` is a minimiser**.
* `LeastSquares.linear_in_values`, `LeastSquares.sum_sensitivity_sq`: **`c · x` is a sum of the
  values with coefficients `hₖ`, and `Σ hₖ² / wₖ = c · z`**.
* `LeastSquares.error_le`: every entry of the exact solution is within the bound of the answer.

## Implementation notes

The matrix is built measure by measure: the work grows with the sum of the squares of the numbers
of unknowns in each measure. The weights and the coefficients are whole numbers, so the matrix
is too. The stiffness is shown once; each further vector costs one residual.

## References

* G. Strang and K. Borre, *Linear Algebra, Geodesy, and GPS*, Wellesley-Cambridge Press, 1997.

## Tags

least squares, adjustment, survey, data reconciliation, uncertainty, redundancy

## Field

- ANZSRC 2020: 490302 Numerical analysis
- MSC 2020: 65F20 Numerical solutions to overdetermined systems, pseudoinverses
-/

@[expose] public section

namespace Englib.LeastSquares

open Englib.SparseSolve

/-- The sum of `d i · g i` over the unknowns. -/
def pairing (n : Nat) (d g : Nat → Rat) : Rat := ((List.range n).map fun i => d i * g i).sum

/-- Every index of the measure is one of the `n` unknowns. -/
def Measure.Within (n : Nat) (m : Measure) : Prop := ∀ p ∈ m.terms, p.1 < n

/-- The weighted sum of squares of the differences between the measures and what `x` gives. -/
def cost (ms : List Measure) (x : Nat → Rat) : Rat :=
  (ms.map fun m => (m.weight : Rat) * (dotQ x m.terms - m.value) ^ 2).sum

lemma dotQ_cons' (x : Nat → Rat) (p : Nat × Int) (l : Row) :
    dotQ x (p :: l) = (p.2 : Rat) * x p.1 + dotQ x l := by simp [dotQ]

lemma dotQ_append' (x : Nat → Rat) (a b : Row) : dotQ x (a ++ b) = dotQ x a + dotQ x b := by
  simp [dotQ]

lemma dotQ_scaled (x : Nat → Rat) (c : Int) (l : Row) :
    dotQ x (l.map fun q => (q.1, c * q.2)) = c * dotQ x l := by
  induction l with
  | nil => simp [dotQ]
  | cons q l ih =>
    rw [List.map_cons, dotQ_cons', dotQ_cons', ih]; push_cast; ring

/-- Changing one term of a sum over the unknowns. -/
lemma pairing_update (n : Nat) (d g : Nat → Rat) (j : Nat) (hj : j < n) (v : Rat) :
    pairing n d (fun i => g i + if j = i then v else 0) = pairing n d g + d j * v := by
  unfold pairing
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    by_cases h : j = n
    · subst h
      have : (List.range j).map (fun i => d i * (g i + if j = i then v else 0)) =
          (List.range j).map fun i => d i * g i := by
        refine List.map_congr_left fun i hi => ?_
        rw [ite_eq_right (Nat.ne_of_gt (List.mem_range.mp hi)), add_zero]
      rw [this, ite_eq_left rfl]; ring
    · rw [ih (by omega), ite_eq_right h]; ring

lemma size_foldl_modify {α : Type} (l : Row) (f : Nat × Int → α → α) (K : Array α) :
    (l.foldl (fun K p => K.modify p.1 (f p)) K).size = K.size := by
  induction l generalizing K with
  | nil => rfl
  | cons p l ih => rw [List.foldl_cons, ih, Array.size_modify]

lemma getD_modify {α : Type} (K : Array α) (j i : Nat) (f : α → α) (d : α) (hi : i < K.size) :
    (K.modify j f).getD i d = if j = i then f (K.getD i d) else K.getD i d := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases h : j = i <;> simp [h, hi]

/-- What adding one measure does to a sum over the unknowns, for the matrix. -/
lemma pairing_addMatrix_aux (n : Nat) (d u : Nat → Rat) (a : Row) (w : Int) (l : Row)
    (hl : ∀ p ∈ l, p.1 < n) (K : Array Row) (hK : K.size = n) :
    pairing n d (fun i => dotQ u ((l.foldl (fun K p =>
        K.modify p.1 fun row => a.map (fun q => (q.1, w * p.2 * q.2)) ++ row) K).getD i [])) =
      pairing n d (fun i => dotQ u (K.getD i [])) + w * dotQ d l * dotQ u a := by
  induction l generalizing K with
  | nil => simp [dotQ]
  | cons p l ih =>
    have hp : p.1 < n := hl p List.mem_cons_self
    rw [List.foldl_cons, ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) _
      (by rw [Array.size_modify, hK]), dotQ_cons']
    have : pairing n d (fun i => dotQ u ((K.modify p.1 fun row =>
          a.map (fun q => (q.1, w * p.2 * q.2)) ++ row).getD i [])) =
        pairing n d (fun i => dotQ u (K.getD i []) +
          if p.1 = i then ((w * p.2 : Int) : Rat) * dotQ u a else 0) := by
      unfold pairing
      congr 1
      refine List.map_congr_left fun i hi => ?_
      dsimp only
      rw [getD_modify _ _ _ _ _ (by rw [hK]; exact List.mem_range.mp hi)]
      split
      · rw [dotQ_append', dotQ_scaled]; ring
      · ring
    rw [this, pairing_update n d _ p.1 hp]
    push_cast; ring

/-- The matrix built from the measures is that of their normal equations. -/
theorem pairing_matrix (n : Nat) (ms : List Measure) (h : ∀ m ∈ ms, m.Within n)
    (d u : Nat → Rat) :
    pairing n d (fun i => dotQ u ((matrix n ms).getD i [])) =
      (ms.map fun m => (m.weight : Rat) * dotQ d m.terms * dotQ u m.terms).sum := by
  have key : ∀ (l : List Measure), (∀ m ∈ l, m.Within n) → ∀ K : Array Row, K.size = n →
      pairing n d (fun i => dotQ u ((l.foldl addMatrix K).getD i [])) =
        pairing n d (fun i => dotQ u (K.getD i [])) +
          (l.map fun m => (m.weight : Rat) * dotQ d m.terms * dotQ u m.terms).sum := by
    intro l
    induction l with
    | nil => simp
    | cons m l ih =>
      intro hl K hK
      have hsize : (addMatrix K m).size = n := by
        rw [addMatrix, size_foldl_modify, hK]
      rw [List.foldl_cons, ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) _ hsize, addMatrix,
        pairing_addMatrix_aux n d u m.terms m.weight m.terms (hl m List.mem_cons_self) K hK,
        List.map_cons, List.sum_cons]
      push_cast; ring
  rw [matrix, key ms h _ (by simp)]
  have : pairing n d (fun i => dotQ u ((Array.replicate n ([] : Row)).getD i [])) = 0 := by
    unfold pairing
    refine List.sum_eq_zero fun v hv => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    have : i < n := List.mem_range.mp hi
    simp [Array.getD_eq_getD_getElem?, this, dotQ]
  rw [this, zero_add]

lemma size_matrix (n : Nat) (ms : List Measure) : (matrix n ms).size = n := by
  have key : ∀ (l : List Measure) (K : Array Row), (l.foldl addMatrix K).size = K.size := by
    intro l
    induction l with
    | nil => simp
    | cons m l ih =>
      intro K
      rw [List.foldl_cons, ih, addMatrix, size_foldl_modify]
  rw [matrix, key]; simp

/-- What adding one measure does to a sum over the unknowns, for the right-hand side. -/
lemma pairing_addRhs_aux (n : Nat) (d : Nat → Rat) (w v : Rat) (l : Row)
    (hl : ∀ p ∈ l, p.1 < n) (f : Array Rat) (hf : f.size = n) :
    pairing n d (ofArray (l.foldl (fun f p => f.modify p.1 fun s => s + w * (p.2 : Rat) * v) f)) =
      pairing n d (ofArray f) + w * dotQ d l * v := by
  induction l generalizing f with
  | nil => simp [dotQ]
  | cons p l ih =>
    have hp : p.1 < n := hl p List.mem_cons_self
    rw [List.foldl_cons, ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) _
      (by rw [Array.size_modify, hf]), dotQ_cons']
    have : pairing n d (ofArray (f.modify p.1 fun s => s + w * (p.2 : Rat) * v)) =
        pairing n d (fun i => ofArray f i + if p.1 = i then w * (p.2 : Rat) * v else 0) := by
      unfold pairing
      congr 1
      refine List.map_congr_left fun i hi => ?_
      dsimp only
      rw [ofArray, getD_modify _ _ _ _ _ (by rw [hf]; exact List.mem_range.mp hi)]
      unfold ofArray
      split <;> simp
    rw [this, pairing_update n d _ p.1 hp]
    ring

/-- The right-hand side built from the measures is that of their normal equations. -/
theorem pairing_rhs (n : Nat) (ms : List Measure) (h : ∀ m ∈ ms, m.Within n) (d : Nat → Rat) :
    pairing n d (ofArray (rhs n ms)) =
      (ms.map fun m => (m.weight : Rat) * dotQ d m.terms * m.value).sum := by
  have key : ∀ (l : List Measure), (∀ m ∈ l, m.Within n) → ∀ f : Array Rat, f.size = n →
      pairing n d (ofArray (l.foldl addRhs f)) = pairing n d (ofArray f) +
        (l.map fun m => (m.weight : Rat) * dotQ d m.terms * m.value).sum := by
    intro l
    induction l with
    | nil => simp
    | cons m l ih =>
      intro hl f hf
      have hsize : (addRhs f m).size = n := by rw [addRhs, size_foldl_modify, hf]
      rw [List.foldl_cons, ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) _ hsize, addRhs,
        pairing_addRhs_aux n d _ _ m.terms (hl m List.mem_cons_self) f hf, List.map_cons,
        List.sum_cons]
      ring
  rw [rhs, key ms h _ (by simp)]
  have : pairing n d (ofArray (Array.replicate n 0)) = 0 := by
    unfold pairing
    refine List.sum_eq_zero fun v hv => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    have : i < n := List.mem_range.mp hi
    simp [ofArray, Array.getD_eq_getD_getElem?, this]
  rw [this, zero_add]

lemma dotQ_sub' (x y : Nat → Rat) (l : Row) :
    dotQ (fun j => y j - x j) l = dotQ y l - dotQ x l := by
  induction l with
  | nil => simp [dotQ]
  | cons p l ih => rw [dotQ_cons', dotQ_cons', dotQ_cons', ih]; ring

/-- **The normal equations give a minimiser.** If `x` solves them, the cost of any `y` is the cost
of `x` plus a sum of squares. -/
theorem cost_eq {n : Nat} {ms : List Measure} (h : ∀ m ∈ ms, m.Within n) {x : Nat → Rat}
    (hx : ∀ i < n, dotQ x ((matrix n ms).getD i []) = ofArray (rhs n ms) i) (y : Nat → Rat) :
    cost ms y = cost ms x +
      (ms.map fun m => (m.weight : Rat) * (dotQ y m.terms - dotQ x m.terms) ^ 2).sum := by
  set d : Nat → Rat := fun j => y j - x j with hd
  have cross : (ms.map fun m => (m.weight : Rat) * dotQ d m.terms * dotQ x m.terms).sum =
      (ms.map fun m => (m.weight : Rat) * dotQ d m.terms * m.value).sum := by
    rw [← pairing_matrix n ms h, ← pairing_rhs n ms h]
    unfold pairing
    congr 1
    refine List.map_congr_left fun i hi => ?_
    dsimp only
    rw [hx i (List.mem_range.mp hi)]
  have expand : ∀ l : List Measure, cost l y = cost l x +
      (l.map fun m => (m.weight : Rat) * (dotQ y m.terms - dotQ x m.terms) ^ 2).sum +
      2 * ((l.map fun m => (m.weight : Rat) * dotQ d m.terms * dotQ x m.terms).sum -
        (l.map fun m => (m.weight : Rat) * dotQ d m.terms * m.value).sum) := by
    intro l
    induction l with
    | nil => simp [cost]
    | cons m l ih =>
      have e : dotQ d m.terms = dotQ y m.terms - dotQ x m.terms := dotQ_sub' x y m.terms
      simp only [cost, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, e]; ring
  rw [expand ms, cross]; ring

/-- The solution of the normal equations makes the cost least. -/
theorem cost_le {n : Nat} {ms : List Measure} (h : ∀ m ∈ ms, m.Within n) {x : Nat → Rat}
    (hx : ∀ i < n, dotQ x ((matrix n ms).getD i []) = ofArray (rhs n ms) i) (y : Nat → Rat) :
    cost ms x ≤ cost ms y := by
  rw [cost_eq h hx y]
  refine le_add_of_nonneg_right (List.sum_nonneg fun v hv => ?_)
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp hv
  positivity

/-- **A derived quantity is a sum of the values read.** With `N x = f` and `N z = c`,
`c · x = Σ hₖ bₖ` with `hₖ = wₖ (aₖ · z)`. -/
theorem linear_in_values {n : Nat} {ms : List Measure} (h : ∀ m ∈ ms, m.Within n)
    {x z c : Nat → Rat}
    (hx : ∀ i < n, dotQ x ((matrix n ms).getD i []) = ofArray (rhs n ms) i)
    (hz : ∀ i < n, dotQ z ((matrix n ms).getD i []) = c i) :
    pairing n x c = (ms.map fun m => (m.weight : Rat) * dotQ z m.terms * m.value).sum := by
  have e1 : pairing n x c = pairing n x fun i => dotQ z ((matrix n ms).getD i []) := by
    unfold pairing
    congr 1
    exact List.map_congr_left fun i hi => by dsimp only; rw [hz i (List.mem_range.mp hi)]
  have e2 : pairing n z (fun i => dotQ x ((matrix n ms).getD i [])) =
      pairing n z (ofArray (rhs n ms)) := by
    unfold pairing
    congr 1
    exact List.map_congr_left fun i hi => by dsimp only; rw [hx i (List.mem_range.mp hi)]
  rw [e1, pairing_matrix n ms h, ← pairing_rhs n ms h, ← e2, pairing_matrix n ms h]
  congr 1
  exact List.map_congr_left fun m _ => by ring

/-- **The variance of a derived quantity**: `Σ hₖ² / wₖ = c · z`, so that independent measures of
variance `σ² / wₖ` give `c · x` the variance `σ² (c · z)`. -/
theorem sum_sensitivity_sq {n : Nat} {ms : List Measure} (h : ∀ m ∈ ms, m.Within n)
    (hw : ∀ m ∈ ms, 0 < m.weight) {z c : Nat → Rat}
    (hz : ∀ i < n, dotQ z ((matrix n ms).getD i []) = c i) :
    (ms.map fun m => ((m.weight : Rat) * dotQ z m.terms) ^ 2 / m.weight).sum = pairing n z c := by
  have e : pairing n z c = pairing n z fun i => dotQ z ((matrix n ms).getD i []) := by
    unfold pairing
    congr 1
    exact List.map_congr_left fun i hi => by dsimp only; rw [hz i (List.mem_range.mp hi)]
  rw [e, pairing_matrix n ms h]
  congr 1
  refine List.map_congr_left fun m hm => ?_
  have : (m.weight : Rat) ≠ 0 := by exact_mod_cast (hw m hm).ne'
  field_simp

/-- What `stiffOk` shows: the form of `K` is at least `μ |x|²`, with `μ = m / cK`. -/
theorem stiffOk_sound {K : Array Row} {cK m cL : Int} {L : List Row}
    (h : stiffOk K cK m cL L = true) :
    0 < stiffness 1 cK m ∧ (∀ x, stiffness 1 cK m * sqn K.size x ≤ quad K x / (1 : Nat)) ∧
      ∀ i < K.size, ∀ p ∈ K.getD i [], p.1 < K.size := by
  simp only [stiffOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨hcK, hm⟩, hcL⟩, hcol⟩, hpsd⟩ := h
  have hc : (0 : Rat) < cK := by exact_mod_cast hcK
  have hst : stiffness 1 cK m = m / cK := by simp [stiffness]
  refine ⟨?_, fun x => ?_, hcol⟩
  · rw [hst]; exact div_pos (by exact_mod_cast hm) hc
  · rw [hst, Nat.cast_one, div_one, div_mul_eq_mul_div, div_le_iff₀ hc]
    have := quad_ge hcL hpsd x
    linarith

/-- **The answer is within the bound**: every solution of `K u = f` is within `e` of `v` in every
entry. -/
theorem error_le {K : Array Row} {cK m cL : Int} {L : List Row} (h : stiffOk K cK m cL L = true)
    {f v u : Nat → Rat} {e : Rat} (he : errorOk K (stiffness 1 cK m) f v e = true)
    (hu : Solves K 1 f u) {i : Nat} (hi : i < K.size) : |u i - v i| ≤ e := by
  obtain ⟨hμ, hK, _⟩ := stiffOk_sound h
  simp only [errorOk, Bool.and_eq_true, decide_eq_true_eq] at he
  have hb := error_sq_le (K := K) (dK := 1) one_pos hμ hK (v := v) hu hi
  have hr : sqn K.size (resid K 1 f v) = resid2 K 1 f v := by
    rw [resid2, foldl_add_eq, zero_add]; rfl
  rw [hr] at hb
  have := le_trans hb he.2
  have h2 : (u i - v i) * (u i - v i) ≤ e * e :=
    le_of_mul_le_mul_left this (mul_pos hμ hμ)
  exact abs_le_of_sq_le_sq (by rw [sq, sq]; exact h2) he.1

end Englib.LeastSquares
