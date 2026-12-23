/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Float.Loop.Defs
public import Englib.Core.Float.Error
public import Englib.Core.MatQ
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Rounding in linear loops that contract over several steps

`x_{t+1} = A x_t + B u_t` computed in floating point: each step adds a rounding error `r_t`
(`|r_t| ≤ δ` component by component, from the bound on dot products), and the error
`e_t = x̂_t − x_t` follows `e_{t+1} = A e_t + r_t`. When `A` contracts in one step (each row of
`|A|` summing to less than one), `Float.recErrUp_spec` bounds it at every step. Most loops
contract only over several steps (an oscillator, a lightly damped closed loop): over `N` steps,
`e_{t+N} = A^N e_t + Σ_{p<N} Aᵖ r_{t+N−1−p}`, so if each row of `|A^N|` sums to at most `q < 1`
the error stays within `V / (1 − q)`, `V` the largest row of `Σ_{p<N} |Aᵖ| δ`. The exact state is
bounded the same way, from `x₀` and the inputs; the computed state is within the exact state
plus the error, which must stay within the bound `X` that `δ` is computed from.

## Main statements

* `Float.unroll`: `N` steps of `z_{t+1} = A z_t + f_t` at once.
* `Float.block_bound`: **a bound at every step from a contraction over `N` steps.**
* `Float.loopErrUp_spec`: **every run in the format of the loop, with any inputs `|u| ≤ U`,
  computes every state within the checker's bound of the exact one.**

## Tags

floating point, rounding error, recurrence, feedback loop, digital filter, matrix power
-/

@[expose] public section

open Matrix Finset

namespace Englib

namespace Float

section Block

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)

/-- **`k` steps at once**: if `z_{t+1} = A z_t + f_t`, then
`z_{t+k} = Aᵏ z_t + Σ_{p<k} Aᵖ f_{t+k−1−p}`. -/
theorem unroll {z f : ℕ → Fin n → ℚ} (hz : ∀ t, z (t + 1) = A *ᵥ z t + f t) (t : ℕ) :
    ∀ k, z (t + k) = (A ^ k) *ᵥ z t + ∑ p ∈ range k, (A ^ p) *ᵥ f (t + k - 1 - p)
  | 0 => by simp
  | k + 1 => by
    rw [show t + (k + 1) = t + k + 1 by omega, hz, unroll hz t k, mulVec_add, mulVec_sum,
      mulVec_mulVec, ← pow_succ', sum_range_succ', pow_zero, one_mulVec]
    have : ∑ p ∈ range k, A *ᵥ (A ^ p *ᵥ f (t + k - 1 - p)) =
        ∑ p ∈ range k, A ^ (p + 1) *ᵥ f (t + (k + 1) - 1 - (p + 1)) := by
      refine sum_congr rfl fun p hp => ?_
      rw [mulVec_mulVec, ← pow_succ']
      congr 2
      omega
    rw [this]
    abel

/-- `|(M v)ᵢ| ≤ Σⱼ |Mᵢⱼ| wⱼ` when `|vⱼ| ≤ wⱼ`. -/
lemma abs_mulVec_le {m : ℕ} (M : Matrix (Fin n) (Fin m) ℚ) {v w : Fin m → ℚ}
    (h : ∀ j, |v j| ≤ w j) (i : Fin n) : |(M *ᵥ v) i| ≤ ∑ j, |M i j| * w j := by
  simp only [mulVec, dotProduct]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)

/-- **A bound at every step from a contraction over `N` steps**: if every row of `|A^N|` sums to
at most `q < 1`, `|(Aᵖ z₀)ᵢ| ≤ Z₀` for `p < N`, and the forcing up to `T` has
`|(Aᵖ f_s)ᵢ| ≤ G_{p,i}` with `Σ_{p<N} G_{p,i} ≤ V`, then `|z_t| ≤ Z₀ + V / (1 − q)` at every step
up to `T`. -/
theorem block_bound {z f : ℕ → Fin n → ℚ} (hz : ∀ t, z (t + 1) = A *ᵥ z t + f t) {N : ℕ}
    (hN : 0 < N) {q V Z0 : ℚ} (hq0 : 0 ≤ q) (hq : q < 1)
    (hqN : ∀ i, ∑ j, |(A ^ N) i j| ≤ q) {G : ℕ → Fin n → ℚ} (hG : ∀ p i, 0 ≤ G p i)
    (hV : ∀ i, ∑ p ∈ range N, G p i ≤ V) (hZ0 : 0 ≤ Z0)
    (hz0 : ∀ p < N, ∀ i, |((A ^ p) *ᵥ z 0) i| ≤ Z0) {T : ℕ}
    (hf : ∀ s < T, ∀ p < N, ∀ i, |((A ^ p) *ᵥ f s) i| ≤ G p i) :
    ∀ t ≤ T, ∀ i, |z t i| ≤ Z0 + V / (1 - q) := by
  have h1q : 0 < 1 - q := by linarith
  -- the forcing over a block, a part of the block, starting at `t`
  have part : ∀ t k, k ≤ N → t + k ≤ T → ∀ i,
      |(∑ p ∈ range k, (A ^ p) *ᵥ f (t + k - 1 - p)) i| ≤ ∑ p ∈ range N, G p i := by
    intro t k hk hT i
    rw [Finset.sum_apply]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p hp => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hk) fun p _ _ => hG p i))
    have := mem_range.mp hp
    exact hf _ (by omega) p (by omega) i
  have key : ∀ k p, p < N → k * N + p ≤ T → ∀ i, |z (k * N + p) i| ≤ Z0 + V / (1 - q) := by
    intro k
    induction k with
    | zero =>
      intro p hp hT i
      simp only [zero_mul, zero_add] at hT ⊢
      have u := unroll A hz 0 p
      simp only [zero_add] at u
      rw [u, Pi.add_apply]
      have a1 := hz0 p hp i
      have a2 := part 0 p hp.le (by omega) i
      simp only [zero_add] at a2
      have hV0 : 0 ≤ V := (sum_nonneg fun p _ => hG p i).trans (hV i)
      have : V ≤ V / (1 - q) := by
        rw [le_div_iff₀ h1q]; nlinarith
      have := abs_add_le (((A ^ p) *ᵥ z 0) i) ((∑ x ∈ range p, A ^ x *ᵥ f (p - 1 - x)) i)
      linarith [hV i]
    | succ k ih =>
      intro p hp hT i
      have hk := ih p hp (by nlinarith) 
      have u := unroll A hz (k * N + p) N
      rw [show (k + 1) * N + p = k * N + p + N by ring, u, Pi.add_apply]
      have a1 : |((A ^ N) *ᵥ z (k * N + p)) i| ≤ q * (Z0 + V / (1 - q)) := by
        refine (abs_mulVec_le _ (fun j => hk j) i).trans ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hqN i)
          (by have := hk i; exact (abs_nonneg _).trans this)
      have a2 := part (k * N + p) N le_rfl (by nlinarith) i
      have := abs_add_le (((A ^ N) *ᵥ z (k * N + p)) i)
        ((∑ x ∈ range N, A ^ x *ᵥ f (k * N + p + N - 1 - x)) i)
      have e1 : q * (Z0 + V / (1 - q)) + V ≤ Z0 + V / (1 - q) := by
        have : V = (1 - q) * (V / (1 - q)) := by field_simp
        nlinarith
      linarith [hV i]
  intro t ht i
  have := key (t / N) (t % N) (Nat.mod_lt _ hN) (by rw [Nat.div_add_mod']; exact ht) i
  rwa [Nat.div_add_mod'] at this

end Block

section Lists

lemma zip_sum_fin : ∀ (n : ℕ) (r x : List ℚ), r.length = n → x.length = n →
    (List.zipWith (· * ·) r x).sum = ∑ j : Fin n, r.getD j 0 * x.getD j 0
  | 0, [], [], _, _ => by simp
  | n + 1, a :: r, b :: x, hr, hx => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hr hx
    rw [Fin.sum_univ_succ, List.zipWith_cons_cons, List.sum_cons, zip_sum_fin n r x hr hx]
    simp
  | 0, _ :: _, _, hr, _ => by simp at hr
  | 0, [], _ :: _, _, hx => by simp at hx
  | _ + 1, [], _, hr, _ => by simp at hr
  | _ + 1, _ :: _, [], _, hx => by simp at hx

lemma atArr_arrOf {n m : ℕ} (f : Fin n → Fin m → ℚ) : atArr (arrOf n m f) = f := by
  funext i j
  simp [atArr, arrOf, Array.getD_eq_getD_getElem?]

lemma list_sum_range (N : ℕ) (f : ℕ → ℚ) :
    ((List.range N).map f).sum = ∑ p ∈ range N, f p := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

lemma powArr_map {n : ℕ} (Am : Fin n → Fin n → ℚ) : ∀ (k : ℕ) (P : Array (Array ℚ)),
    (powArr Am k P).map (atArr (n := n) (m := n)) =
      (List.range (k + 1)).map fun p => MatQ.ofMat (MatQ.asMat Am ^ p * MatQ.asMat (atArr P))
  | 0, P => by simp [powArr]
  | k + 1, P => by
    have hm : (fun i j => MatQ.sum fun l => Am i l * atArr (n := n) (m := n) P l j) =
        MatQ.ofMat (MatQ.asMat Am * MatQ.asMat (atArr (n := n) (m := n) P)) :=
      MatQ.mul_eq Am (atArr P)
    rw [powArr, List.map_cons, powArr_map Am k, atArr_arrOf, hm]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    rw [pow_zero, one_mul]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, Nat.succ_eq_add_one, pow_succ, mul_assoc]

lemma le_foldl_max' {α : Type} (f : α → ℚ) : ∀ (l : List α) (m : ℚ),
    m ≤ l.foldl (fun m a => max m (f a)) m ∧ ∀ a ∈ l, f a ≤ l.foldl (fun m a => max m (f a)) m
  | [], m => by simp
  | a :: l, m => by
    obtain ⟨h1, h2⟩ := le_foldl_max' f l (max m (f a))
    refine ⟨le_trans (le_max_left _ _) h1, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact le_trans (le_max_right _ _) h1
    · exact h2 b hb

lemma maxFin_spec {n : ℕ} (f : Fin n → ℚ) : 0 ≤ maxFin n f ∧ ∀ i, f i ≤ maxFin n f :=
  ⟨(le_foldl_max' f _ 0).1, fun i => (le_foldl_max' f _ 0).2 i (List.mem_finRange i)⟩

lemma rowDeltas_spec {F : Fmt} {X U : ℚ} : ∀ {A B : List (List ℚ)} {ds : List ℚ},
    rowDeltas F X U A B = some ds → A.length = B.length ∧ ∀ i < A.length,
      ∃ q, recRow F (A.getD i []) (B.getD i []) X 0 U = some q ∧ ds.getD i 0 = q.2
  | [], [], ds, h => by simp
  | ra :: A, rb :: B, ds, h => by
    simp only [rowDeltas] at h
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ds', hds, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hl, hi⟩ := rowDeltas_spec hds
    refine ⟨by simp [hl], fun i hi' => ?_⟩
    rcases i with _ | i
    · exact ⟨q, by simpa using hq, rfl⟩
    · obtain ⟨q', h1, h2⟩ := hi i (by simpa using hi')
      exact ⟨q', by simpa using h1, by simpa using h2⟩
  | [], _ :: _, _, h => by simp [rowDeltas] at h
  | _ :: _, [], _, h => by simp [rowDeltas] at h

lemma recStep_row {F : Fmt} : ∀ {A B : List (List ℚ)} {v v' : List ℚ}, RecStep F A B v v' →
    ∀ i < (A.zip B).length,
      RSum F (List.zipWith (· * ·) (A.getD i [] ++ B.getD i []) v) (v'.getD i 0)
  | [], _, _, _, _, i, hi => by simp at hi
  | _ :: _, [], _, _, _, i, hi => by simp at hi
  | ra :: A, rb :: B, v, v', h, i, hi => by
    simp only [RecStep, List.zip_cons_cons] at h
    obtain ⟨y, ys, hy, hys, rfl⟩ := List.forall₂_cons_left_iff.mp h
    rcases i with _ | i
    · simpa using hy
    · simpa using recStep_row (A := A) (B := B) hys i (by simpa using hi)

lemma recExact_getD : ∀ (A B : List (List ℚ)) (v : List ℚ), ∀ i < (A.zip B).length,
    (recExact A B v).getD i 0 = (List.zipWith (· * ·) (A.getD i [] ++ B.getD i []) v).sum
  | [], _, _, i, hi => by simp at hi
  | _ :: _, [], _, i, hi => by simp at hi
  | ra :: A, rb :: B, v, i, hi => by
    rcases i with _ | i
    · simp [recExact]
    · simpa [recExact] using recExact_getD A B v i (by simpa using hi)

lemma forall₂_of_getD {E : ℚ} : ∀ (n : ℕ) (a b : List ℚ), a.length = n → b.length = n →
    (∀ i : Fin n, |a.getD i 0 - b.getD i 0| ≤ E) → List.Forall₂ (fun x y => |x - y| ≤ E) a b
  | 0, [], [], _, _, _ => List.Forall₂.nil
  | n + 1, x :: a, y :: b, ha, hb, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at ha hb
    refine List.Forall₂.cons (by simpa using h 0) (forall₂_of_getD n a b ha hb fun i => ?_)
    simpa using h i.succ
  | 0, _ :: _, _, ha, _, _ => by simp at ha
  | 0, [], _ :: _, _, hb, _ => by simp at hb
  | _ + 1, [], _, ha, _, _ => by simp at ha
  | _ + 1, _ :: _, [], _, hb, _ => by simp at hb

end Lists

section Core

/-- **The loop in vectors**: a computed state `x̂` within `δ` of one exact step from itself while
`|x̂| ≤ X`, and the exact state `x`, stay within `X` and within `V / (1 − q)` of each other at
every step, when `A` contracts over `N` steps (`q`), `V` bounds the rounding carried over `N`
steps, `W` the inputs and `X₀` the first `N` exact states from `x₀`, and they fit in `X`. -/
theorem loop_core {n m N : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (B : Matrix (Fin n) (Fin m) ℚ)
    {xh x : ℕ → Fin n → ℚ} {u : ℕ → Fin m → ℚ} {δ : Fin n → ℚ} {U X q V W X0 : ℚ}
    (hN : 0 < N) (hq0 : 0 ≤ q) (hq : q < 1) (hqN : ∀ i, ∑ j, |(A ^ N) i j| ≤ q)
    (hδ : ∀ j, 0 ≤ δ j) (hV : ∀ i, ∑ p ∈ range N, ∑ j, |(A ^ p) i j| * δ j ≤ V)
    (hU : 0 ≤ U) (hu : ∀ t k, |u t k| ≤ U)
    (hW : ∀ i, ∑ p ∈ range N, ∑ k, |(A ^ p * B : Matrix (Fin n) (Fin m) ℚ) i k| * U ≤ W)
    (hX0 : ∀ p < N, ∀ i, |((A ^ p) *ᵥ x 0) i| ≤ X0) (hX00 : 0 ≤ X0)
    (hfit : X0 + W / (1 - q) + V / (1 - q) ≤ X)
    (hx : ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) (h0 : xh 0 = x 0)
    (hr : ∀ t, (∀ i, |xh t i| ≤ X) → ∀ i, |xh (t + 1) i - (A *ᵥ xh t + B *ᵥ u t) i| ≤ δ i) :
    ∀ t i, |xh t i| ≤ X ∧ |xh t i - x t i| ≤ V / (1 - q) := by
  have h1q : 0 < 1 - q := by linarith
  have hGe : ∀ p i, 0 ≤ ∑ j, |(A ^ p) i j| * δ j :=
    fun p i => sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hδ j)
  have hGx : ∀ p i, 0 ≤ ∑ k, |(A ^ p * B : Matrix (Fin n) (Fin m) ℚ) i k| * U :=
    fun p i => sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) hU
  -- the exact state, at every step
  have hxb : ∀ t i, |x t i| ≤ X0 + W / (1 - q) := by
    intro t i
    exact block_bound A hx hN hq0 hq hqN
      (G := fun p i => ∑ k, |(A ^ p * B : Matrix (Fin n) (Fin m) ℚ) i k| * U) hGx hW hX00 hX0
      (T := t) (fun s _ p _ i => by
        rw [mulVec_mulVec]; exact abs_mulVec_le _ (fun k => hu s k) i) t le_rfl i
  -- the error, up to one step after a run within `X`
  have herr : ∀ T, (∀ t ≤ T, ∀ i, |xh t i| ≤ X) → ∀ t ≤ T + 1, ∀ i,
      |xh t i - x t i| ≤ V / (1 - q) := by
    intro T hT t ht i
    have he : ∀ s, (xh - x) (s + 1) = A *ᵥ (xh - x) s +
        (xh (s + 1) - (A *ᵥ xh s + B *ᵥ u s)) := by
      intro s
      simp only [Pi.sub_apply, hx, mulVec_sub]
      abel
    have := block_bound A he hN hq0 hq hqN (G := fun p i => ∑ j, |(A ^ p) i j| * δ j) hGe hV
      le_rfl (fun p _ i => by simp [h0]) (T := T + 1) (fun s hs p _ i =>
        abs_mulVec_le _ (fun j => by
          simpa using hr s (hT s (by omega)) j) i) t ht i
    simpa using this
  have hV0 : ∀ i : Fin n, 0 ≤ V := fun i =>
    (sum_nonneg fun p _ => hGe p i).trans (hV i)
  have hW0 : ∀ i : Fin n, 0 ≤ W := fun i =>
    (sum_nonneg fun p _ => hGx p i).trans (hW i)
  have run : ∀ T, ∀ t ≤ T, ∀ i, |xh t i| ≤ X := by
    intro T
    induction T with
    | zero =>
      intro t ht i
      obtain rfl : t = 0 := by omega
      have := hX0 0 hN i
      simp only [pow_zero, one_mulVec] at this
      rw [h0]
      have : 0 ≤ V / (1 - q) := div_nonneg (hV0 i) h1q.le
      have : 0 ≤ W / (1 - q) := div_nonneg (hW0 i) h1q.le
      linarith
    | succ T ih =>
      intro t ht i
      rcases Nat.lt_or_ge t (T + 1) with h | h
      · exact ih t (by omega) i
      obtain rfl : t = T + 1 := by omega
      have e1 := herr T ih (T + 1) le_rfl i
      have e2 := hxb (T + 1) i
      have := abs_sub_abs_le_abs_sub (xh (T + 1) i) (x (T + 1) i)
      linarith
  intro t i
  exact ⟨run t t le_rfl i, herr t (run t) t (by omega) i⟩

end Core

section Lists2

lemma row_sum {n m : ℕ} {ra rb v w : List ℚ} (h1 : ra.length = n) (h2 : v.length = n)
    (h3 : rb.length = m) (h4 : w.length = m) :
    (List.zipWith (· * ·) (ra ++ rb) (v ++ w)).sum =
      ∑ j : Fin n, ra.getD j 0 * v.getD j 0 + ∑ k : Fin m, rb.getD k 0 * w.getD k 0 := by
  rw [List.zipWith_append (by omega), List.sum_append, zip_sum_fin n ra v h1 h2,
    zip_sum_fin m rb w h3 h4]

end Lists2

lemma foldl_max_spec (l : List ℚ) : 0 ≤ l.foldl max 0 ∧ ∀ a ∈ l, a ≤ l.foldl max 0 :=
  le_foldl_max' id l 0

lemma getD_mem_or {l : List ℚ} (j : ℕ) : l.getD j 0 ∈ l ∨ l.getD j 0 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases hj : l[j]? with
  | none => exact Or.inr rfl
  | some a => exact Or.inl (List.mem_of_getElem? hj)

lemma bound_of_fin {l : List ℚ} {n : ℕ} {X : ℚ} (hl : l.length = n)
    (h : ∀ i : Fin n, |vecOf n l i| ≤ X) : ∀ z ∈ l, |z| ≤ X := by
  intro z hz
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
  have := h ⟨k, hl ▸ hk⟩
  simpa [vecOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] using this

lemma recTraj_length {A B : List (List ℚ)} {x0 : List ℚ} {u : ℕ → List ℚ}
    (hA : A.length = x0.length) (hB : B.length = x0.length) :
    ∀ t, (recTraj A B x0 u t).length = x0.length
  | 0 => rfl
  | t + 1 => by simp [recTraj, recExact, hA, hB]

/-- **Every run of the loop stays within the checker's bound of the exact loop**: if
`loopErrUp F A B x₀ U X N = some r`, every run in the format `F` from `x₀`, with any inputs
`|u_t| ≤ U` (component by component) and each row of `A x + B u` rounded as `RSum` allows,
computes every state within `r` of the exact state `recTraj`, component by component, at every
step. It does not cover a run whose rounding is not of this model (fused operations are, other
orders of summation are; see `RSum`), nor overflow outside `F.max` (the state stays within `X`). -/
theorem loopErrUp_spec {F : Fmt} {A B : List (List ℚ)} {x0 : List ℚ} {U X r : ℚ} {N : ℕ}
    (h : loopErrUp F A B x0 U X N = some r) {xh u : ℕ → List ℚ} (hx0 : xh 0 = x0)
    (hub : ∀ t, ∀ z ∈ u t, |z| ≤ U) (hlu : ∀ t, ∀ rb ∈ B, rb.length = (u t).length)
    (hrun : ∀ t, RecStep F A B (xh t ++ u t) (xh (t + 1))) (t : ℕ) :
    List.Forall₂ (fun a b => |a - b| ≤ r) (xh t) (recTraj A B x0 u t) := by
  unfold loopErrUp at h
  dsimp only at h
  split at h
  case isFalse => cases h
  rename_i hc
  obtain ⟨hu, he, hU, hX, hN, hA, hB, hAl, hBl⟩ := hc
  split at h
  case h_1 => cases h
  rename_i ds hds
  split at h
  case isFalse => cases h
  rename_i hc
  cases h
  set n := x0.length with hn
  set m := (B.headD []).length with hm
  set Am := matOf n n A
  set Bm := matOf n m B
  have hone : atArr (n := n) (m := n) (arrOf n n fun i j => if i = j then 1 else 0) =
      MatQ.ofMat (1 : Matrix (Fin n) (Fin n) ℚ) := by
    rw [atArr_arrOf]; funext i j; simp [Matrix.one_apply]
  have hps : (powArr (atArr (n := n) (m := n) (arrOf n n Am)) N
      (arrOf n n fun i j => if i = j then 1 else 0)).map (atArr (n := n) (m := n)) =
      (List.range (N + 1)).map fun p => MatQ.ofMat (MatQ.asMat Am ^ p) := by
    rw [powArr_map, atArr_arrOf, hone]
    simp
  have hlow : ((List.range (N + 1)).map fun p => MatQ.ofMat (MatQ.asMat Am ^ p)).take N =
      (List.range N).map fun p => MatQ.ofMat (MatQ.asMat Am ^ p) := by
    rw [← List.map_take, List.take_range, min_eq_left (Nat.le_succ N)]
  have hPN : ((List.range (N + 1)).map fun p => MatQ.ofMat (MatQ.asMat Am ^ p)).getD N
      (fun _ _ => 0) = MatQ.ofMat (MatQ.asMat Am ^ N) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Nat.lt_succ_self N)]
    rfl
  rw [hps, hlow, hPN] at hc ⊢
  simp only [List.map_map] at hc ⊢
  obtain ⟨hq, hfit⟩ := hc
  set q := maxFin n fun i => MatQ.sum fun j => qabs (MatQ.ofMat (MatQ.asMat Am ^ N) i j)
  set V := maxFin n fun i => (List.map ((fun P => MatQ.sum fun j =>
    qabs (P i j) * vecOf n (List.map qabs ds) j) ∘ fun p => MatQ.ofMat (MatQ.asMat Am ^ p))
    (List.range N)).sum
  set W := maxFin n fun i => (List.map ((fun P => MatQ.sum fun k =>
    qabs (MatQ.mul P Bm i k) * U) ∘ fun p => MatQ.ofMat (MatQ.asMat Am ^ p)) (List.range N)).sum
  set X0 := List.foldl max 0 (List.map ((fun P => maxFin n fun i =>
    qabs (MatQ.mulVec P (vecOf n x0) i)) ∘ fun p => MatQ.ofMat (MatQ.asMat Am ^ p)) (List.range N))
  set δ := vecOf n (List.map qabs ds)
  -- the facts on the lists
  have hAi : ∀ i : Fin n, (A.getD i []).length = n := by
    intro i
    have : A.getD i [] ∈ A := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
    simpa using List.all_eq_true.mp hAl _ this
  have hBi : ∀ i : Fin n, (B.getD i []).length = m ∧ ∀ t, (B.getD i []).length = (u t).length := by
    intro i
    have : B.getD i [] ∈ B := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
    exact ⟨by simpa using List.all_eq_true.mp hBl _ this, fun t => hlu t _ this⟩
  have hzip : (A.zip B).length = n := by simp [hA, hB]
  have hxl : ∀ t, (xh t).length = n := by
    intro t
    cases t with
    | zero => rw [hx0]
    | succ t => rw [← (hrun t).length_eq, hzip]
  have htl := recTraj_length (u := u) hA hB
  have hrow : ∀ (v w : List ℚ) (i : Fin n), v.length = n → w.length = m →
      (List.zipWith (· * ·) (A.getD i [] ++ B.getD i []) (v ++ w)).sum =
        (MatQ.asMat Am *ᵥ vecOf n v + MatQ.asMat Bm *ᵥ vecOf m w) i := by
    intro v w i hv hw
    rw [row_sum (hAi i) hv (hBi i).1 hw]
    rfl
  -- the vectors
  have hx : ∀ t, vecOf n (recTraj A B x0 u (t + 1)) =
      MatQ.asMat Am *ᵥ vecOf n (recTraj A B x0 u t) + MatQ.asMat Bm *ᵥ vecOf m (u t) := by
    intro t
    funext i
    have hlt : (i : ℕ) < (A.zip B).length := by omega
    rw [← hrow _ _ i (htl t) (((hBi i).2 t).symm.trans (hBi i).1)]
    exact recExact_getD A B _ i hlt
  have hr : ∀ t, (∀ i, |vecOf n (xh t) i| ≤ X) → ∀ i,
      |vecOf n (xh (t + 1)) i - (MatQ.asMat Am *ᵥ vecOf n (xh t) +
        MatQ.asMat Bm *ᵥ vecOf m (u t)) i| ≤ δ i := by
    intro t hb i
    obtain ⟨hl, hi⟩ := rowDeltas_spec hds
    obtain ⟨qq, hqq, hd⟩ := hi i (by omega)
    have := recRow_spec hu he hX le_rfl hU (x := xh t) (u := u t) (by rw [hAi i, hxl t])
      ((hBi i).2 t) (bound_of_fin (hxl t) hb) (List.forall₂_same.mpr fun a _ => by simp)
      (hub t) (recStep_row (hrun t) i (by omega)) hqq
    rw [← hrow _ _ i (hxl t) (((hBi i).2 t).symm.trans (hBi i).1)] 
    refine this.2.trans ?_
    rw [← hd]
    change ds.getD i 0 ≤ (List.map qabs ds).getD i 0
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases ds[(i : ℕ)]? with
    | none => simp
    | some a => simpa [qabs_eq] using le_abs_self a
  have hδ : ∀ j, 0 ≤ δ j := by
    intro j
    change 0 ≤ (List.map qabs ds).getD j 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases ds[(j : ℕ)]? with
    | none => simp
    | some a => simp [qabs_eq]
  have hu' : ∀ t k, |vecOf m (u t) k| ≤ U := by
    intro t k
    rcases getD_mem_or (l := u t) k with h | h
    · exact hub t _ h
    · simp only [vecOf, h, abs_zero]; exact hU
  have hqN : ∀ i, ∑ j, |(MatQ.asMat Am ^ N) i j| ≤ q := by
    intro i
    have := (maxFin_spec fun i => MatQ.sum fun j => qabs (MatQ.ofMat (MatQ.asMat Am ^ N) i j)).2 i
    refine (le_of_eq ?_).trans this
    simp only [MatQ.sum_eq, qabs_eq]
  have hV : ∀ i, ∑ p ∈ range N, ∑ j, |(MatQ.asMat Am ^ p) i j| * δ j ≤ V := by
    intro i
    have := (maxFin_spec fun i => (List.map ((fun P => MatQ.sum fun j =>
      qabs (P i j) * δ j) ∘ fun p => MatQ.ofMat (MatQ.asMat Am ^ p)) (List.range N)).sum).2 i
    refine (le_of_eq ?_).trans this
    simp only [list_sum_range, Function.comp_apply, MatQ.sum_eq, qabs_eq]
  have hW : ∀ i, ∑ p ∈ range N, ∑ k,
      |(MatQ.asMat Am ^ p * MatQ.asMat Bm : Matrix (Fin n) (Fin m) ℚ) i k| * U ≤ W := by
    intro i
    have := (maxFin_spec fun i => (List.map ((fun P => MatQ.sum fun k =>
      qabs (MatQ.mul P Bm i k) * U) ∘ fun p => MatQ.ofMat (MatQ.asMat Am ^ p))
      (List.range N)).sum).2 i
    refine (le_of_eq ?_).trans this
    rw [list_sum_range]
    refine sum_congr rfl fun p _ => ?_
    rw [Function.comp_apply, MatQ.sum_eq, MatQ.mul_eq]
    simp only [qabs_eq]
  have hX0 : ∀ p < N, ∀ i, |((MatQ.asMat Am ^ p) *ᵥ vecOf n (recTraj A B x0 u 0)) i| ≤ X0 := by
    intro p hp i
    have h1 := (maxFin_spec fun i => qabs (MatQ.mulVec (MatQ.ofMat (MatQ.asMat Am ^ p))
      (vecOf n x0) i)).2 i
    have h2 := (foldl_max_spec (List.map ((fun P => maxFin n fun i =>
      qabs (MatQ.mulVec P (vecOf n x0) i)) ∘ fun p => MatQ.ofMat (MatQ.asMat Am ^ p))
      (List.range N))).2 _ (List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩)
    refine le_trans (le_of_eq ?_) (h1.trans h2)
    simp only [MatQ.mulVec_eq, qabs_eq, recTraj]
  have core := loop_core (MatQ.asMat Am) (MatQ.asMat Bm) (xh := fun t => vecOf n (xh t))
    (x := fun t => vecOf n (recTraj A B x0 u t)) (u := fun t => vecOf m (u t)) hN
    (maxFin_spec fun i => MatQ.sum fun j => qabs (MatQ.ofMat (MatQ.asMat Am ^ N) i j)).1 hq hqN
    hδ hV hU hu' hW hX0 (foldl_max_spec (List.map ((fun P => maxFin n fun i =>
      qabs (MatQ.mulVec P (vecOf n x0) i)) ∘ fun p => MatQ.ofMat (MatQ.asMat Am ^ p))
      (List.range N))).1 hfit hx
    (by simp [hx0, recTraj]) hr
  refine forall₂_of_getD n _ _ (hxl t) (htl t) fun i => (core t i).2

end Float

end Englib
