/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Lanes
public import Englib.Core.NeuralNet.Sweep.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity

/-!
# Backward bounds of many linear forms in one sweep

A network, or any calculation without loops, gives values `z_0, z_1, …`, each from earlier ones. Say
that each value lies between two linear forms of earlier values: `c + Σ w_j z_j ≤ z_k` and a second
one below `−z_k`. (An input lies between its two bounds, forms without terms.) Then a linear form in
the values has a lower bound, found by going back from the last value to the first: a coefficient at
least 0 takes the form below the value, one below 0 the form below its opposite.

Here all forms of a list go back together. The coefficients of one value in all the forms are the
lanes of one large integer (`Englib.Core.Lanes`), so that a weight multiplies them all at once. All
numbers are integers over a power of 2. A coefficient is rounded down before it is used, and the
bound pays for that (`Cell.e`). The program keeps bounds of the sizes of the lanes, and gives no
answer when a lane might be too small for its number.

## Main definitions

* `Sweep.Cell.Ok`, `Sweep.Step.Ok`: the meaning of a cell and of a step: the value lies between its
  two forms.

## Main statements

* `Sweep.stepBack_le`, `Sweep.stepOwn_le`: one value back keeps a lower bound, in every lane.
* `Sweep.run_le`: **every number that a sweep gives is a lower bound of its form**.

## Tags

bound propagation, linear relaxation, packed arithmetic, neural network

## Summary

- Contents: lower bounds of many linear forms in values that lie between linear forms of earlier
  values, all in one backward sweep on packed integers
- Results: **each number found is a true lower bound of its form**
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace Sweep

open Lanes
open Finset

/-! ### Rows -/

/-- What `encode` holds. -/
lemma decode_encode (w : ℤ) : decode (encode w) = w := by
  unfold decode encode
  split_ifs <;> omega

/-- The terms of a row made from terms. -/
@[simp] lemma terms_of (ts : Array (ℕ × ℤ)) : (Row.of ts).terms = ts := by
  refine Array.ext (by simp [Row.terms, Row.of]) fun i h1 h2 => ?_
  simp [Row.terms, Row.of, Array.getD_eq_getD_getElem?, h2, decode_encode]

@[simp] lemma terms_empty : ({} : Row).terms = #[] := by simp [Row.terms]

/-- **`addRow` adds the terms of the row**, as `addTerms` does. -/
lemma addRow_eq (s : ℕ) (r : Row) (A : ℤ) (T : Array ℤ) :
    addRow s r A T = r.terms.toList.foldl (fun T p => T.modify (s + p.1) (· + p.2 * A)) T := by
  have hf : ∀ (i : ℕ) (T : Array ℤ), (if r.ws.getD i 0 < 2 then T else
      T.modify (s + r.ix.getD i 0) fun t : ℤ =>
        if (r.ws.getD i 0 % 2 == 1) == decide (A < 0) then
          t + ((r.ws.getD i 0 / 2 * A.natAbs : ℕ) : ℤ) else
        t - ((r.ws.getD i 0 / 2 * A.natAbs : ℕ) : ℤ)) =
      T.modify (s + r.ix.getD i 0) fun t => t + decode (r.ws.getD i 0) * A := by
    intro i T
    generalize r.ws.getD i 0 = w
    by_cases h2 : w < 2
    · rw [ite_eq_left h2]
      have h0 : decode w = 0 := by unfold decode; split_ifs <;> omega
      refine Array.ext (by simp) fun k h3 h4 => ?_
      simp [h0, Array.getElem_modify]
    · rw [ite_eq_right h2]
      congr 1
      funext t
      unfold decode
      rcases Nat.mod_two_eq_zero_or_one w with h | h <;> rcases lt_or_ge A 0 with hA | hA
      · simp [h, hA, abs_of_neg hA]
      · simp [h, not_lt.2 hA, abs_of_nonneg hA]
      · simp [h, hA, abs_of_neg hA]
      · simp [h, not_lt.2 hA, abs_of_nonneg hA]; ring
  unfold addRow Row.terms
  dsimp only
  simp only [hf]
  rw [Array.toList_map, Array.toList_range, List.foldl_map]
  generalize r.ws.size = m
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.fold_succ, ih, List.range_succ, List.foldl_append]; rfl

/-! ### Values between linear forms -/

/-- `Σ w_j z_(s + j)` over the terms of a row. -/
noncomputable def dotZ (z : ℕ → ℝ) (s : ℕ) (row : List (ℕ × ℤ)) : ℝ :=
  (row.map fun p => (p.2 : ℝ) * z (s + p.1)).sum

/-- A cell for value `k` reads earlier values, and its sizes are right. -/
structure Cell.Wf (q : Cell) (k : ℕ) : Prop where
  /-- The first form reads earlier values. -/
  lo_lt : ∀ p ∈ q.lo.terms.toList, q.s + p.1 < k
  /-- So does the second. -/
  ng_lt : q.same = false → ∀ p ∈ q.ng.terms.toList, q.s + p.1 < k
  /-- The sizes of the terms of the first form. -/
  lo_abs : absRow q.lo.terms ≤ q.abs
  /-- The sizes of the terms of the second form. -/
  ng_abs : q.same = false → absRow q.ng.terms ≤ q.abs

/-- **What a cell says of value `k`**: it lies between the two forms. -/
structure Cell.Ok (q : Cell) (k : ℕ) (z : ℕ → ℝ) : Prop where
  /-- The first form is below the value. -/
  low : (q.c : ℝ) + dotZ z q.s q.lo.terms.toList ≤ 2 ^ fracBits * z k
  /-- The second form is below its opposite. -/
  neg : (q.d : ℝ) + (if q.same then -dotZ z q.s q.lo.terms.toList
    else dotZ z q.s q.ng.terms.toList) ≤ -(2 ^ fracBits * z k)
  /-- The value is not below `−e`. -/
  err : -(2 ^ fracBits * z k) ≤ q.e

/-- A step for value `k` reads earlier values, and its sizes are right. -/
def Step.Wf (k : ℕ) : Step → Prop
  | .cell q => q.Wf k
  | .own idx _ => ∀ p < idx.size, idx.getD p 0 < k

/-- **What a step says of value `k` in lane `r`.** -/
def Step.Ok (k : ℕ) (z : ℕ → ℝ) (r : ℕ) : Step → Prop
  | .cell q => q.Ok k z
  | .own idx f => ∀ x : ℤ, ∑ p ∈ range idx.size, (((f r x).1.getD p 0 : ℤ) : ℝ) * z (idx.getD p 0) +
      ((f r x).2 : ℝ) ≤ x * z k

lemma absRow_eq (row : Array (ℕ × ℤ)) : absRow row = (row.toList.map fun p => p.2.natAbs).sum := by
  unfold absRow
  rw [← Array.foldl_toList]
  have : ∀ (l : List (ℕ × ℤ)) (s : ℕ), l.foldl (fun s p => s + p.2.natAbs) s =
      s + (l.map fun p => p.2.natAbs).sum := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih => intro s; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; ring
  rw [this, Nat.zero_add]

variable {K R n : ℕ} {z : ℕ → ℝ}

/-- `T` holds the coefficients `t k r` of value `k` in form `r`. -/
def Holds (K R n : ℕ) (T : Array ℤ) (t : ℕ → ℕ → ℤ) : Prop :=
  n ≤ T.size ∧ ∀ k < n, T.getD k 0 = pk K R (t k)

lemma getD_modify (T : Array ℤ) (i k : ℕ) (f : ℤ → ℤ) (hi : i < T.size) :
    (T.modify i f).getD k 0 = if k = i then f (T.getD k 0) else T.getD k 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases h : i = k
  · subst h; simp [hi]
  · simp [h, show ¬ k = i from fun h' => h h'.symm]

/-- A value that is not read again may be cleared. -/
lemma Holds.clear {T : Array ℤ} {t : ℕ → ℕ → ℤ} (h : Holds K R n T t) :
    Holds K R n (T.setIfInBounds n 0) t := by
  refine ⟨by simpa using h.1, fun k hk => ?_⟩
  rw [← h.2 k hk]
  simp [Array.getD_eq_getD_getElem?, show ¬ n = k by omega]

/-- **Terms added in every lane.** -/
lemma addTerms_spec {α : ℕ → ℤ} {m : ℕ} (hα : ∀ r < R, |α r| ≤ m) (z : ℕ → ℝ) (s : ℕ) :
    ∀ (row : List (ℕ × ℤ)) (T : Array ℤ) (t : ℕ → ℕ → ℤ), Holds K R n T t →
      (∀ p ∈ row, s + p.1 < n) →
      ∃ t', Holds K R n (row.foldl (fun T p => T.modify (s + p.1) (· + p.2 * pk K R α)) T) t' ∧
        (∀ k < n, ∀ r < R, |t' k r| ≤ |t k r| + (row.map fun p => p.2.natAbs).sum * m) ∧
        ∀ r, ∑ k ∈ range n, (t' k r : ℝ) * z k = ∑ k ∈ range n, (t k r : ℝ) * z k +
          α r * dotZ z s row
  | [], T, t, hT, _ => ⟨t, hT, fun k _ r _ => by simp, fun r => by simp [dotZ]⟩
  | p :: row, T, t, hT, hi => by
    have hp := hi p (by simp)
    let t1 : ℕ → ℕ → ℤ := fun k r => t k r + if k = s + p.1 then p.2 * α r else 0
    have h1 : Holds K R n (T.modify (s + p.1) (· + p.2 * pk K R α)) t1 := by
      refine ⟨by simpa using hT.1, fun k hk => ?_⟩
      rw [getD_modify _ _ _ _ (hp.trans_le hT.1), hT.2 k hk]
      split_ifs with h
      · rw [← pk_smul, ← pk_add]
        exact pk_congr fun r _ => by simp [t1, h]
      · exact pk_congr fun r _ => by simp [t1, h]
    obtain ⟨t', a1, a2, a3⟩ := addTerms_spec hα z s row _ t1 h1 fun q hq => hi q (by simp [hq])
    refine ⟨t', a1, fun k hk r hr => (a2 k hk r hr).trans ?_, fun r => ?_⟩
    · have h2 : |t1 k r| ≤ |t k r| + p.2.natAbs * m := by
        simp only [t1]
        refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
        split_ifs
        · rw [abs_mul, Int.natCast_natAbs]
          exact mul_le_mul_of_nonneg_left (hα r hr) (abs_nonneg _)
        · rw [abs_zero]; positivity
      rw [List.map_cons, List.sum_cons]
      push_cast at h2 ⊢
      linarith
    · rw [a3 r]
      have : ∑ k ∈ range n, (t1 k r : ℝ) * z k =
          ∑ k ∈ range n, (t k r : ℝ) * z k + α r * (p.2 * z (s + p.1)) := by
        have h3 : ∀ k ∈ range n, (t1 k r : ℝ) * z k = (t k r : ℝ) * z k +
            if k = s + p.1 then (α r : ℝ) * (p.2 * z (s + p.1)) else 0 := by
          intro k _
          simp only [t1]
          split_ifs with h
          · subst h; push_cast; ring
          · push_cast; ring
        rw [sum_congr rfl h3, sum_add_distrib, sum_ite_eq' (range n) (s + p.1)]
        simp [hp]
      rw [this]
      simp only [dotZ, List.map_cons, List.sum_cons]
      ring

/-- What a sweep has gathered stands for the coefficients `t` and the constants `c`. -/
structure Rep (K R n : ℕ) (st : Sw) (t : ℕ → ℕ → ℤ) (c : ℕ → ℤ) : Prop where
  /-- The coefficients. -/
  T : Holds K R n st.T t
  /-- Their sizes. -/
  M : ∀ k < n, ∀ r < R, |t k r| ≤ st.M
  /-- The constants. -/
  C : st.C = pk K R c
  /-- Their sizes. -/
  Mc : ∀ r < R, |c r| ≤ st.Mc

/-- The value of form `r`, less what rounding may have cost. -/
noncomputable def val (n : ℕ) (z : ℕ → ℝ) (st : Sw) (t : ℕ → ℕ → ℤ) (c : ℕ → ℤ) (r : ℕ) : ℝ :=
  c r - st.loss + ∑ k ∈ range n, (t k r : ℝ) * z k

/-- One lane: a coefficient `x` of a value `y` between two forms with values `L` and `N`. -/
lemma lane_le {w : ℕ} {x : ℤ} {y L N e : ℝ} (hL : L ≤ 2 ^ w * y) (hN : N ≤ -(2 ^ w * y))
    (he : -(2 ^ w * y) ≤ e) (h0 : 0 ≤ e) :
    ((x / 2 ^ w).toNat : ℝ) * L + ((-(x / 2 ^ w)).toNat : ℝ) * N - e ≤ x * y := by
  set a := x / 2 ^ w with ha
  have h2 : (0 : ℝ) < 2 ^ w := by positivity
  have h3 : ((a.toNat : ℕ) : ℝ) - ((-a).toNat : ℕ) = a := by
    have : ((a.toNat : ℕ) : ℤ) - ((-a).toNat : ℕ) = a := by omega
    exact_mod_cast this
  have h4 : (0 : ℝ) ≤ (a.toNat : ℕ) := by positivity
  have h5 : (0 : ℝ) ≤ ((-a).toNat : ℕ) := by positivity
  -- what the rounding leaves, as a part of `2^w`
  have h6 : (0 : ℤ) ≤ x % 2 ^ w := Int.emod_nonneg _ (by positivity)
  have h7 : x % 2 ^ w < 2 ^ w := Int.emod_lt_of_pos _ (by positivity)
  have h8 : (x : ℝ) = 2 ^ w * a + ((x % 2 ^ w : ℤ) : ℝ) := by
    have := Int.mul_ediv_add_emod x (2 ^ w)
    rw [← ha] at this
    exact_mod_cast this.symm
  have h6' : (0 : ℝ) ≤ ((x % 2 ^ w : ℤ) : ℝ) := by exact_mod_cast h6
  have h7' : ((x % 2 ^ w : ℤ) : ℝ) ≤ 2 ^ w := by
    have : ((x % 2 ^ w : ℤ) : ℝ) ≤ ((2 ^ w : ℤ) : ℝ) := by exact_mod_cast h7.le
    simpa using this
  have h9 : -e ≤ ((x % 2 ^ w : ℤ) : ℝ) * y := by
    rcases le_total 0 y with hy | hy
    · have := mul_nonneg h6' hy; linarith
    · have := mul_le_mul_of_nonpos_right h7' hy; linarith
  have g1 := mul_le_mul_of_nonneg_left hL h4
  have g2 := mul_le_mul_of_nonneg_left hN h5
  have g3 : ((a.toNat : ℕ) : ℝ) * (2 ^ w * y) + ((-a).toNat : ℕ) * (-(2 ^ w * y)) =
      2 ^ w * a * y := by rw [← h3]; ring
  rw [h8, add_mul]
  linarith

/-- **One value back keeps a lower bound**, in every lane. -/
theorem stepBack_le {w : ℕ} {ts : List ℕ} (hw : w = fracBits) (hK : w + 1 ≤ K)
    (ht : ∀ t ∈ ts, t ≤ K) {q : Cell}
    (hq : q.Wf n) {st : Sw} {t : ℕ → ℕ → ℤ} {c : ℕ → ℤ} (h : Rep K R (n + 1) st t c)
    (hM : st.M < 2 ^ (K - 1)) :
    ∃ t' c', Rep K R n (stepBack (masks K w ts R) q n st) t' c' ∧
      ∀ r < R, q.Ok n z →
        val n z (stepBack (masks K w ts R) q n st) t' c' r ≤ val (n + 1) z st t c r := by
  obtain ⟨T, C, loss, M, Mc⟩ := st
  have hT := h.T
  have hMt := h.M
  have hC := h.C
  have hMc := h.Mc
  dsimp only at hT hMt hC hMc hM
  have hX := hT.2 n (Nat.lt_succ_self n)
  have hbig : ∀ r < R, |t n r| < 2 ^ (K - 1) := fun r hr =>
    (hMt n (Nat.lt_succ_self n) r hr).trans_lt (by exact_mod_cast hM)
  have hT' : Holds K R n T t :=
    ⟨by have := hT.1; omega, fun k hk => hT.2 k (by omega)⟩
  unfold stepBack
  dsimp only
  rw [hX]
  by_cases h0 : pk K R (t n) = 0
  · -- no form uses this value
    rw [ite_eq_left h0]
    have hz := pk_eq_zero (by omega) hbig h0
    refine ⟨t, c, ⟨hT', fun k hk => hMt k (by omega), hC, hMc⟩, fun r hr _ => ?_⟩
    unfold val
    rw [sum_range_succ, hz r hr]; simp
  rw [ite_eq_right h0, split_spec hK hbig]
  dsimp only
  replace hT' := hT'.clear
  generalize T.setIfInBounds n 0 = T at hT' ⊢
  set p : ℕ → ℕ := fun r => (t n r / 2 ^ w).toNat with hp
  set g : ℕ → ℕ := fun r => (-(t n r / 2 ^ w)).toNat with hg
  -- a bound of the parts
  have hb0 : ∀ r < R, p r ≤ M >>> w + 1 ∧ g r ≤ M >>> w + 1 := by
    intro r hr
    have h1 := abs_le.1 (hMt n (Nat.lt_succ_self n) r hr)
    have h2 : t n r / 2 ^ w ≤ (M : ℤ) / 2 ^ w := Int.ediv_le_ediv (by positivity) h1.2
    have h3 : -(M : ℤ) / 2 ^ w ≤ t n r / 2 ^ w := Int.ediv_le_ediv (by positivity) h1.1
    have h4 : -((M : ℤ) / 2 ^ w) - 1 ≤ -(M : ℤ) / 2 ^ w := by
      rw [Int.le_ediv_iff_mul_le (by positivity)]
      have h5 := Int.mul_ediv_add_emod (M : ℤ) (2 ^ w)
      have h6 := Int.emod_lt_of_pos (M : ℤ) (show (0 : ℤ) < 2 ^ w by positivity)
      nlinarith
    have h5 : ((M >>> w : ℕ) : ℤ) = (M : ℤ) / 2 ^ w := by
      rw [Nat.shiftRight_eq_div_pow]; push_cast; rfl
    simp only [hp, hg]
    omega
  have hsmall : ∀ r < R, p r < 2 ^ K ∧ g r < 2 ^ K := by
    intro r hr
    have h1 := hb0 r hr
    have h2 : M >>> w ≤ M := Nat.shiftRight_le M w
    have h3 : 2 ^ K = 2 ^ (K - 1) + 2 ^ (K - 1) := by
      rw [← two_mul, ← pow_succ']; congr 1; omega
    have : 0 < 2 ^ (K - 1) := Nat.two_pow_pos _
    omega
  rw [show (masks K w ts R).w = w from rfl, pkN_lor (fun r hr => (hsmall r hr).1)
    fun r hr => (hsmall r hr).2]
  generalize hb : capOf (pkN K R fun r => p r ||| g r) (M >>> w + 1) (masks K w ts R).caps = b
  have hbp : ∀ r < R, p r ≤ b ∧ g r ≤ b := by
    intro r hr
    -- one of the two parts is 0
    have h0 : p r = 0 ∨ g r = 0 := by simp only [hp, hg]; omega
    have h1 := capOf_spec (K := K) ht (R := R) (b := M >>> w + 1) (p := fun r => p r ||| g r)
      (fun r hr => Nat.or_lt_two_pow (hsmall r hr).1 (hsmall r hr).2) (fun r hr => by
        have h2 := hb0 r hr
        have h3 : p r = 0 ∨ g r = 0 := by simp only [hp, hg]; omega
        rcases h3 with h3 | h3 <;> simp only [h3, Nat.zero_or, Nat.or_zero] <;> omega) r hr
    change (p r ||| g r) ≤ capOf _ _ (masks K w ts R).caps at h1
    rw [hb] at h1
    rcases h0 with h0 | h0 <;> simp only [h0, Nat.zero_or, Nat.or_zero] at h1 <;>
      exact ⟨by omega, by omega⟩
  -- the constants
  let c' : ℕ → ℤ := fun r => c r + q.c * p r + q.d * g r
  have hC' : C + q.c * (pkN K R p : ℕ) + q.d * (pkN K R g : ℕ) = pk K R c' := by
    rw [hC, pk_cast, pk_cast, ← pk_smul, ← pk_smul, ← pk_add, ← pk_add]
  have hMc' : ∀ r < R, |c' r| ≤ ((Mc + (q.c.natAbs + q.d.natAbs) * b : ℕ) : ℤ) := by
    intro r hr
    obtain ⟨h1, h2⟩ := hbp r hr
    have h1' : (p r : ℤ) ≤ b := by exact_mod_cast h1
    have h2' : (g r : ℤ) ≤ b := by exact_mod_cast h2
    have e1 : |q.c * (p r : ℤ)| ≤ |q.c| * b := by
      rw [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ p r by positivity)]
      exact mul_le_mul_of_nonneg_left h1' (abs_nonneg _)
    have e2 : |q.d * (g r : ℤ)| ≤ |q.d| * b := by
      rw [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ g r by positivity)]
      exact mul_le_mul_of_nonneg_left h2' (abs_nonneg _)
    push_cast
    have := hMc r hr
    calc |c' r| ≤ |c r| + |q.c * (p r : ℤ)| + |q.d * (g r : ℤ)| := abs_add_three _ _ _
      _ ≤ _ := by rw [add_mul]; linarith
  have key : ∀ (t' : ℕ → ℕ → ℤ), (∀ r < R, ∑ k ∈ range n, (t' k r : ℝ) * z k =
      ∑ k ∈ range n, (t k r : ℝ) * z k + p r * dotZ z q.s q.lo.terms.toList +
        g r * (if q.same then -dotZ z q.s q.lo.terms.toList else dotZ z q.s q.ng.terms.toList)) →
      ∀ r < R, q.Ok n z → ((c' r : ℤ) : ℝ) - ((loss + q.e : ℕ) : ℝ) +
        ∑ k ∈ range n, (t' k r : ℝ) * z k ≤
        c r - loss + ∑ k ∈ range (n + 1), (t k r : ℝ) * z k := by
    intro t' ht' r hr hz
    have hlow := hz.low
    have hneg := hz.neg
    have herr := hz.err
    rw [← hw] at hlow hneg herr
    have := lane_le (x := t n r) hlow hneg herr (by positivity)
    rw [ht' r hr, sum_range_succ]
    simp only [c', hp, hg]
    push_cast
    linarith
  have habs : ∀ (row : Array (ℕ × ℤ)), absRow row ≤ q.abs →
      (((row.toList.map fun p => p.2.natAbs).sum : ℕ) : ℤ) * b ≤ q.abs * b := by
    intro row hrow
    rw [← absRow_eq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hrow) (by positivity)
  have hall := habs q.lo.terms hq.lo_abs
  cases hs : q.same with
  | true =>
    have hA : (pkN K R p : ℤ) - (pkN K R g : ℕ) = pk K R fun r => (p r : ℤ) - g r := by
      have := pk_add (K := K) R (fun r => (p r : ℤ) - g r) fun r => (g r : ℤ)
      simp only [sub_add_cancel] at this
      rw [pk_cast, pk_cast]; linarith
    obtain ⟨t', a1, a2, a3⟩ := addTerms_spec (K := K) (m := b)
      (α := fun r => (p r : ℤ) - g r) (fun r hr => by
        have := hbp r hr; rw [abs_le]; constructor <;> omega)
      z q.s q.lo.terms.toList T t hT' hq.lo_lt
    refine ⟨t', c', ⟨?_, fun k hk r hr => ?_, hC', hMc'⟩, ?_⟩
    · simp only [ite_true]
      rw [hA, addRow_eq]; exact a1
    · have h1 := a2 k hk r hr
      have h2 := hMt k (by omega) r hr
      have h3 : (0 : ℤ) ≤ q.abs * b := by positivity
      push_cast at h1 hall ⊢
      linarith
    · refine key t' fun r _ => ?_
      rw [a3 r, hs]; push_cast; simp only [ite_true]; ring
  | false =>
    obtain ⟨t1, a1, a2, a3⟩ := addTerms_spec (K := K) (m := b)
      (α := fun r => (p r : ℤ)) (fun r hr => by
        have := hbp r hr; rw [abs_le]; constructor <;> omega)
      z q.s q.lo.terms.toList T t hT' hq.lo_lt
    obtain ⟨t', b1, b2, b3⟩ := addTerms_spec (K := K) (m := b)
      (α := fun r => (g r : ℤ)) (fun r hr => by
        have := hbp r hr; rw [abs_le]; constructor <;> omega) z q.s q.ng.terms.toList _ t1 a1
      (hq.ng_lt hs)
    have hall2 := habs q.ng.terms (hq.ng_abs hs)
    refine ⟨t', c', ⟨?_, fun k hk r hr => ?_, hC', hMc'⟩, ?_⟩
    · simp only [Bool.false_eq_true, ite_false]
      simp only [pk_cast, addRow_eq]; exact b1
    · have h1 := a2 k hk r hr
      have h2 := hMt k (by omega) r hr
      have h3 := b2 k hk r hr
      push_cast at h1 h3 hall hall2 ⊢
      linarith
    · refine key t' fun r _ => ?_
      rw [b3 r, a3 r, hs]; push_cast; rfl

lemma le_foldl_max {α : Type} (f : α → ℕ) : ∀ (l : List α) (m : ℕ),
    m ≤ l.foldl (fun m a => max m (f a)) m ∧ ∀ a ∈ l, f a ≤ l.foldl (fun m a => max m (f a)) m
  | [], m => by simp
  | b :: l, m => by
    obtain ⟨h1, h2⟩ := le_foldl_max f l (max m (f b))
    refine ⟨(le_max_left _ _).trans h1, fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · exact (le_max_right _ _).trans h1
    · exact h2 a ha

lemma le_maxOf {α : Type} (f : α → ℕ) {l : List α} {a : α} (h : a ∈ l) : f a ≤ maxOf f l :=
  (le_foldl_max f l 0).2 a h

/-- Coefficients of their own added in every lane, to the values `idx` in turn. -/
lemma addOwn_spec (z : ℕ → ℝ) (idx : Array ℕ) (g : ℕ → ℕ → ℤ) (b : ℕ → ℕ)
    (hb : ∀ p, ∀ r < R, |g p r| ≤ b p) : ∀ (ps : List ℕ) (T : Array ℤ) (t : ℕ → ℕ → ℤ),
      Holds K R n T t → (∀ p ∈ ps, idx.getD p 0 < n) →
      ∃ t', Holds K R n (ps.foldl (fun T p => T.modify (idx.getD p 0) (· + pk K R (g p))) T) t' ∧
        (∀ k < n, ∀ r < R, |t' k r| ≤ |t k r| + (ps.map b).sum) ∧
        ∀ r, ∑ k ∈ range n, (t' k r : ℝ) * z k = ∑ k ∈ range n, (t k r : ℝ) * z k +
          (ps.map fun p => (g p r : ℝ) * z (idx.getD p 0)).sum
  | [], T, t, hT, _ => ⟨t, hT, fun k _ r _ => by simp, fun r => by simp⟩
  | p :: ps, T, t, hT, hi => by
    -- one term with the weight 1
    obtain ⟨t1, a1, a2, a3⟩ := addTerms_spec (K := K) (m := b p) (α := g p) (hb p) z 0
      [(idx.getD p 0, 1)] T t hT (by simpa using hi p (by simp))
    obtain ⟨t', b1, b2, b3⟩ := addOwn_spec z idx g b hb ps _ t1 a1
      fun q hq => hi q (by simp [hq])
    refine ⟨t', ?_, fun k hk r hr => ?_, fun r => ?_⟩
    · simpa using b1
    · have h1 := a2 k hk r hr
      have h2 := b2 k hk r hr
      rw [List.map_cons, List.sum_cons]
      push_cast at h1 h2 ⊢
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.natAbs_one,
        Nat.cast_one, add_zero, one_mul] at h1
      linarith
    · rw [b3 r, a3 r, List.map_cons, List.sum_cons]
      simp [dotZ]; ring

lemma sum_map_range (f : ℕ → ℝ) (m : ℕ) : ((List.range m).map f).sum = ∑ p ∈ range m, f p := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- **One value back with forms of its own for each lane keeps a lower bound**, in every lane whose
forms are right. -/
theorem stepOwn_le {w : ℕ} {ts : List ℕ} (hK : 0 < K) {idx : Array ℕ} {f : ℕ → ℤ → Array ℤ × ℤ}
    (hi : ∀ p < idx.size, idx.getD p 0 < n) {st : Sw} {t : ℕ → ℕ → ℤ} {c : ℕ → ℤ}
    (h : Rep K R (n + 1) st t c) (hM : st.M < 2 ^ (K - 1)) :
    ∃ t' c', Rep K R n (stepOwn (masks K w ts R) R idx f n st) t' c' ∧
      ∀ r < R, (Step.own idx f).Ok n z r →
        val n z (stepOwn (masks K w ts R) R idx f n st) t' c' r ≤ val (n + 1) z st t c r := by
  obtain ⟨T, C, loss, M, Mc⟩ := st
  have hT := h.T
  have hMt := h.M
  have hC := h.C
  have hMc := h.Mc
  dsimp only at hT hMt hC hMc hM
  have hX := hT.2 n (Nat.lt_succ_self n)
  have hbig : ∀ r < R, |t n r| < 2 ^ (K - 1) := fun r hr =>
    (hMt n (Nat.lt_succ_self n) r hr).trans_lt (by exact_mod_cast hM)
  have hT' : Holds K R n T t :=
    ⟨by have := hT.1; omega, fun k hk => hT.2 k (by omega)⟩
  unfold stepOwn
  dsimp only
  rw [hX]
  by_cases h0 : pk K R (t n) = 0
  · rw [ite_eq_left h0]
    have hz := pk_eq_zero hK hbig h0
    refine ⟨t, c, ⟨hT', fun k hk => hMt k (by omega), hC, hMc⟩, fun r hr _ => ?_⟩
    unfold val
    rw [sum_range_succ, hz r hr]; simp
  rw [ite_eq_right h0, lanes_spec hK hbig]
  replace hT' := hT'.clear
  generalize T.setIfInBounds n 0 = T at hT' ⊢
  set rs := ((List.range R).map (t n)).mapIdx f with hrs
  have hlen : rs.length = R := by simp [hrs]
  have hget : ∀ r < R, rs[r]? = some (f r (t n r)) := fun r hr => by
    simp [hrs, hr]
  have hmem : ∀ r < R, f r (t n r) ∈ rs := fun r hr => List.mem_of_getElem? (hget r hr)
  have hjoin : ∀ g : Array ℤ × ℤ → ℤ, join K (rs.map g) = pk K R fun r => g (f r (t n r)) := by
    intro g
    rw [join_eq, List.length_map, hlen]
    refine pk_congr fun r hr => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hget r hr]; rfl
  simp only [show (masks K w ts R).K = K from rfl, hjoin]
  obtain ⟨t', a1, a2, a3⟩ := addOwn_spec (K := K) (R := R) z idx
    (fun p r => (f r (t n r)).1.getD p 0)
    (fun p => maxOf (fun r => (r.1.getD p 0).natAbs) rs) (fun p r hr => by
      rw [← Int.natCast_natAbs]
      exact_mod_cast le_maxOf (fun r : Array ℤ × ℤ => (r.1.getD p 0).natAbs) (hmem r hr))
    (List.range idx.size) T t hT' fun p hp => hi p (List.mem_range.1 hp)
  refine ⟨t', fun r => c r + (f r (t n r)).2, ⟨a1, fun k hk r hr => ?_, ?_, fun r hr => ?_⟩,
    fun r hr hz => ?_⟩
  · have h1 := a2 k hk r hr
    have h2 := hMt k (by omega) r hr
    push_cast at h1 ⊢
    linarith
  · dsimp only
    rw [hC, pk_add]
  · have h1 := le_maxOf (fun r : Array ℤ × ℤ => r.2.natAbs) (hmem r hr)
    have h2 := hMc r hr
    have h3 : |(f r (t n r)).2| ≤ (maxOf (fun r : Array ℤ × ℤ => r.2.natAbs) rs : ℕ) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast h1
    push_cast
    exact (abs_add_le _ _).trans (add_le_add h2 h3)
  · have h1 := hz (t n r)
    unfold val
    dsimp only
    rw [a3 r, sum_range_succ, sum_map_range]
    push_cast
    linarith

/-- **A sweep keeps a lower bound**, in every lane whose steps are right. -/
theorem sweep_le {w : ℕ} {ts : List ℕ} (hw : w = fracBits) (hK : w + 1 ≤ K)
    (ht : ∀ t ∈ ts, t ≤ K)
    {step : ℕ → Step} : ∀ (n : ℕ), (∀ k < n, (step k).Wf k) →
      ∀ {st st' : Sw} {t : ℕ → ℕ → ℤ} {c : ℕ → ℤ}, Rep K R n st t c →
        sweep (masks K w ts R) R step n st = some st' →
          ∃ c', st'.C = pk K R c' ∧ ∀ r < R, |c' r| ≤ st'.Mc ∧
            ((∀ k < n, (step k).Ok k z r) → (c' r : ℝ) - st'.loss ≤ val n z st t c r)
  | 0, _, st, st', t, c, h, hs => by
    obtain rfl := Option.some.inj hs
    exact ⟨c, h.C, fun r hr => ⟨h.Mc r hr, fun _ => by simp [val]⟩⟩
  | n + 1, hc, st, st', t, c, h, hs => by
    rw [sweep] at hs
    split_ifs at hs with hM
    have hn := hc n (Nat.lt_succ_self n)
    have key : ∀ st1 : Sw, (∃ t1 c1, Rep K R n st1 t1 c1 ∧
        ∀ r < R, (step n).Ok n z r → val n z st1 t1 c1 r ≤ val (n + 1) z st t c r) →
        sweep (masks K w ts R) R step n st1 = some st' →
          ∃ c', st'.C = pk K R c' ∧ ∀ r < R, |c' r| ≤ st'.Mc ∧
            ((∀ k < n + 1, (step k).Ok k z r) →
              (c' r : ℝ) - st'.loss ≤ val (n + 1) z st t c r) := by
      rintro st1 ⟨t1, c1, h1, h2⟩ hs'
      obtain ⟨c', a1, a2⟩ := sweep_le hw hK ht n (fun k hk => hc k (by omega)) h1 hs'
      exact ⟨c', a1, fun r hr => ⟨(a2 r hr).1, fun hz => ((a2 r hr).2 fun k hk =>
        hz k (by omega)).trans (h2 r hr (hz n (Nat.lt_succ_self n)))⟩⟩
    cases hst : step n with
    | cell q =>
      rw [hst] at hs hn key
      exact key _ (stepBack_le hw hK ht hn h hM) hs
    | own idx f =>
      rw [hst] at hs hn key
      exact key _ (stepOwn_le (by omega) hn h hM) hs

/-! ### The forms at the start -/

/-- 1 in one lane. -/
lemma pk_one : ∀ {R r₀ : ℕ}, r₀ < R → pk K R (fun r => if r = r₀ then 1 else 0) = (2 ^ K) ^ r₀
  | R + 1, 0, _ => by
    rw [pk, pk_congr (b := fun _ => 0) fun r _ => by simp, pk_zero]; simp
  | R + 1, r₀ + 1, h => by
    rw [pk]
    simp only [Nat.add_right_cancel_iff]
    rw [pk_one (by omega)]
    simp [pow_succ']

/-- The coefficients at the start: form `i` of the list is in lane `r₀ + i`. -/
lemma start_spec (z : ℕ → ℝ) : ∀ (fs : List Lin) (r₀ : ℕ), r₀ + fs.length ≤ R →
    (∀ f ∈ fs, ∀ p ∈ f.1.toList, p.1 < n) → ∀ (T : Array ℤ) (t : ℕ → ℕ → ℤ), Holds K R n T t →
      ∃ t', Holds K R n (start K fs ((2 ^ K) ^ r₀) T) t' ∧
        (∀ k < n, ∀ r < R, |t' k r| ≤ |t k r| + (fs.map fun f => absRow f.1).sum) ∧
        ∀ r, ∑ k ∈ range n, (t' k r : ℝ) * z k = ∑ k ∈ range n, (t k r : ℝ) * z k +
          if r₀ ≤ r then (match fs[r - r₀]? with
            | some f => dotZ z 0 f.1.toList
            | none => 0) else 0
  | [], r₀, _, _, T, t, hT => ⟨t, hT, fun k _ r _ => by simp, fun r => by simp⟩
  | f :: fs, r₀, hR, hi, T, t, hT => by
    rw [List.length_cons] at hR
    obtain ⟨t1, a1, a2, a3⟩ := addTerms_spec (K := K) (R := R) (m := 1)
      (α := fun r => if r = r₀ then 1 else 0) (fun r _ => by split_ifs <;> simp) z 0 f.1.toList T t
      hT (by simpa using hi f (by simp))
    obtain ⟨t', b1, b2, b3⟩ := start_spec z fs (r₀ + 1) (by omega)
      (fun g hg => hi g (by simp [hg])) _ t1 a1
    refine ⟨t', ?_, fun k hk r hr => ?_, fun r => ?_⟩
    · rw [start, ← pow_succ, addTerms, ← Array.foldl_toList]
      rw [pk_one (by omega)] at b1
      exact b1
    · have h1 := a2 k hk r hr
      have h2 := b2 k hk r hr
      rw [← absRow_eq] at h1
      rw [List.map_cons, List.sum_cons]
      push_cast at h1 h2 ⊢
      linarith
    · rw [b3 r, a3 r]
      rcases lt_trichotomy r r₀ with h | h | h
      · simp [show ¬ r₀ ≤ r by omega, show ¬ r₀ + 1 ≤ r by omega, show ¬ r = r₀ by omega]
      · subst h; simp
      · simp only [show r₀ ≤ r by omega, show r₀ + 1 ≤ r by omega, show ¬ r = r₀ by omega,
          ite_true, ite_false, show r - r₀ = r - (r₀ + 1) + 1 by omega, List.getElem?_cons_succ]
        simp

/-- `run_le` for lanes of `K` bits. -/
lemma runWith_le (hK : fracBits + 1 ≤ K) (ht : ∀ t ∈ sizeBits, t ≤ K) {step : ℕ → Step} {n : ℕ}
    (hc : ∀ k < n, (step k).Wf k) {fs : List Lin} {vs : List ℤ}
    (hi : (fs.all fun f => f.1.all fun p => decide (p.1 < n)) = true)
    (h : runWith K step n fs = some vs) :
    vs.length = fs.length ∧ ∀ (i : ℕ) (f : Lin), fs[i]? = some f →
      (∀ k < n, (step k).Ok k z i) → ((vs.getD i 0 : ℤ) : ℝ) ≤ f.2 + dotZ z 0 f.1.toList := by
  unfold runWith at h
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  · next st' hs =>
    split_ifs at h with hMc
    obtain rfl := Option.some.inj h
    have hi' : ∀ f ∈ fs, ∀ p ∈ f.1.toList, p.1 < n := by
      intro f hf p hp
      have := List.all_eq_true.1 hi f hf
      rw [← Array.all_toList, List.all_eq_true] at this
      simpa using this p hp
    have h0 : Holds K fs.length n (Array.replicate n (0 : ℤ)) fun _ _ => 0 :=
      ⟨by simp, fun k hk => by simp [Array.getD_eq_getD_getElem?, hk, pk_zero]⟩
    obtain ⟨t, a1, a2, a3⟩ := start_spec (R := fs.length) z fs 0 (by omega) hi' _ _ h0
    have hj : ∀ r, (fs.map (·.2)).getD r 0 = match fs[r]? with
        | some f => f.2
        | none => 0 := by
      intro r; rw [List.getD_eq_getElem?_getD, List.getElem?_map]; cases fs[r]? <;> rfl
    have hrep : Rep K fs.length n
        ⟨start K fs 1 (Array.replicate n 0), join K (fs.map (·.2)), 0,
          (fs.map fun f => absRow f.1).sum, (fs.map fun f => f.2.natAbs).sum⟩ t
        fun r => (fs.map (·.2)).getD r 0 := by
      refine ⟨by simpa using a1, fun k hk r hr => by simpa using a2 k hk r hr, ?_, fun r hr => ?_⟩
      · dsimp only
        rw [join_eq, List.length_map]
      · dsimp only
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hr]
        simp only [Option.map_some, Option.getD_some]
        rw [← Int.natCast_natAbs]
        have : ∀ l : List ℕ, ∀ x ∈ l, x ≤ l.sum := fun l x hx => List.le_sum_of_mem hx
        exact_mod_cast this _ _ (List.mem_map_of_mem (f := fun f : Lin => f.2.natAbs)
          (List.getElem_mem hr))
    obtain ⟨c', b1, b2⟩ := sweep_le (z := z) rfl hK ht n hc hrep hs
    have hlanes := lanes_spec (w := fracBits) (ts := sizeBits) (K := K) (by omega)
      (R := fs.length) (a := c') fun r hr => (b2 r hr).1.trans_lt (by exact_mod_cast hMc)
    rw [b1, hlanes]
    refine ⟨by simp, fun i f hf hz => ?_⟩
    have hlt : i < fs.length := (List.getElem?_eq_some_iff.1 hf).1
    have h1 := (b2 i hlt).2 hz
    unfold val at h1
    dsimp only at h1
    rw [a3 i, hj i, hf] at h1
    simp only [Nat.zero_le, ite_true, Nat.sub_zero, hf] at h1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
      Option.map_some, Option.getD_some]
    push_cast
    push_cast at h1
    simpa using h1

/-- **Every number that a sweep gives is a lower bound of its form**, if the steps are right in its
lane. -/
theorem run_le {step : ℕ → Step} {n : ℕ} (hc : ∀ k < n, (step k).Wf k)
    {fs : List Lin} {vs : List ℤ} (h : run step n fs = some vs) :
    vs.length = fs.length ∧ ∀ (i : ℕ) (f : Lin), fs[i]? = some f →
      (∀ k < n, (step k).Ok k z i) → ((vs.getD i 0 : ℤ) : ℝ) ≤ f.2 + dotZ z 0 f.1.toList := by
  unfold run at h
  split_ifs at h with hi
  split at h
  · exact runWith_le (by decide) (by decide) hc hi h
  · next vs' h' =>
    obtain rfl := Option.some.inj h
    exact runWith_le (by decide) (by decide) hc hi h'

end Sweep

end NeuralNet

end Englib
