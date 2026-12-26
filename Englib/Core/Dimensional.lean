/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Dimensional.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Dimensional analysis: Buckingham's Π theorem, unit independence, normalized equations

A physical relation between quantities cannot depend on the units they are measured in. This is
the whole of dimensional analysis, and it is a theorem: **any relation between `n` quantities
that does not change with the units can be written as a relation between `k = n − r`
dimensionless groups**, `r` the number of dimensionally independent quantities among them
(Buckingham's Π theorem; E. Buckingham, *On physically similar systems; illustrations of the use
of dimensional equations*, Physical Review 4 (1914) 345–376). Scale models, dimensionless
numbers (Reynolds, Froude, Mach …), normalized equations and scaling laws all rest on it.

A set of groups (`PiSet`, checked by `PiSet.okB`) comes with the data of its proof: the
quantities split into `r` repeating quantities, dimensionally independent (a left inverse `L` of
their dimensions), and `k` others, on which the groups' exponents form an invertible matrix (its
inverse `N`). From these identities, all checked exactly:

* the groups are dimensionless, linearly independent (`PiSet.independent`), and every
  dimensionless product of powers of the quantities is a product of powers of the groups, in one
  way only (`PiSet.span`): they are a complete set;
* **Buckingham's Π theorem** (`PiSet.pi_theorem`): a function of the positive quantities that is
  unchanged by every change of units is a function of the groups alone;
* the value of each group does not depend on the units (`PiSet.group_invariant`).

The algebra (`span`, `independent`) holds over any field, so over the rationals of the
certificates and over the reals of the theorem.

**Normalized equations** (`NormEq`): writing each quantity as a scale (a product of powers of
reference quantities) times a dimensionless value, and dividing by a reference scale, gives an
equation in dimensionless values whose coefficients are dimensionless groups (`1/Re`, `Fr`,
…). `NormEq.normalized_iff`: for any positive references, **the equation holds exactly when its
normalized form does**.

## Main definitions

* `Dimensional.PiSet`, `Dimensional.PiSet.okB`; `Dimensional.NormEq`, `Dimensional.NormEq.okB`
  (in `Englib.Core.Dimensional.Defs`).
* `Dimensional.PiSet.rescale`: the values of the quantities in other units;
  `Dimensional.PiSet.groupValue`: the value of a group.

## Main statements

* `Dimensional.PiSet.span`, `Dimensional.PiSet.independent`: the groups are a basis of the
  dimensionless products.
* `Dimensional.PiSet.pi_theorem`: **Buckingham's Π theorem**.
* `Dimensional.PiSet.group_invariant`: **a group's value does not depend on the units**.
* `Dimensional.NormEq.normalized_iff`: **an equation holds exactly when its normalized form
  does**.

## Implementation notes

The checker computes `rep`, `L` and `N` by exact elimination; nothing of that computation is
trusted. Units are changed by scaling each base unit by a positive factor `λ b`: a quantity of
dimension `∏ b ^ D b q` is then multiplied by `∏ b, λ b ^ D b q` (with `λ b` the size of the old
base unit in the new one). Quantities are positive (magnitudes).

## Summary

- Contents: dimensional analysis: dimensionless groups, Buckingham's Π theorem, unit
  independence, normalized equations
- Results: **a checked set of groups is complete and independent; any unit-free relation is a
  relation between the groups (Π theorem); group values do not depend on units; an equation
  holds exactly when its normalized form does**
-/

@[expose] public section

open Finset

namespace Englib

namespace Dimensional

theorem sumFin_eq (n : Nat) (f : Fin n → ℚ) : sumFin n f = ∑ i, f i := by
  rw [sumFin, Fin.sum_univ_def]

theorem delta_eq {n : Nat} (i j : Fin n) : delta i j = if i = j then 1 else 0 := rfl

/-! ### The algebra, over any field -/

section Algebra

variable {K : Type*} [Field K] {n m k r : Nat}

/-- The identities that make a set of groups complete, over a field `K` (`PiSet.facts`). -/
structure Facts (D : Fin m → Fin n → K) (G : Fin k → Fin n → K) (rep : Fin r → Fin n)
    (nonrep : Fin k → Fin n) (side : Fin n → Fin r ⊕ Fin k) (L : Fin r → Fin m → K)
    (N : Fin k → Fin k → K) : Prop where
  /-- Every group is dimensionless. -/
  dimless : ∀ i b, ∑ q, D b q * G i q = 0
  /-- `L` is a left inverse of the repeating quantities' dimensions. -/
  left : ∀ i j, ∑ b, L i b * D b (rep j) = if i = j then 1 else 0
  /-- `N` is a right inverse of the groups' exponents on the other quantities. -/
  mn : ∀ i j, ∑ l, G i (nonrep l) * N l j = if i = j then 1 else 0
  /-- `N` is a left inverse of the same. -/
  nm : ∀ i j, ∑ l, N i l * G l (nonrep j) = if i = j then 1 else 0
  /-- A quantity said to be repeating is. -/
  side_rep : ∀ q j, side q = .inl j → rep j = q
  /-- A quantity said to be other is. -/
  side_nonrep : ∀ q i, side q = .inr i → nonrep i = q
  /-- Each repeating quantity is said so. -/
  rep_side : ∀ j, side (rep j) = .inl j
  /-- Each other quantity is said so. -/
  nonrep_side : ∀ i, side (nonrep i) = .inr i

namespace Facts

variable {D : Fin m → Fin n → K} {G : Fin k → Fin n → K} {rep : Fin r → Fin n}
  {nonrep : Fin k → Fin n} {side : Fin n → Fin r ⊕ Fin k} {L : Fin r → Fin m → K}
  {N : Fin k → Fin k → K} (h : Facts D G rep nonrep side L N)
include h

/-- The quantities, as the repeating ones and the others. -/
def equiv : Fin n ≃ Fin r ⊕ Fin k where
  toFun := side
  invFun := Sum.elim rep nonrep
  left_inv q := by
    cases hq : side q with
    | inl j => exact h.side_rep q j hq
    | inr i => exact h.side_nonrep q i hq
  right_inv s := by
    cases s with
    | inl j => exact h.rep_side j
    | inr i => exact h.nonrep_side i

/-- A sum over the quantities is the sum over the repeating ones plus the sum over the
others. -/
theorem sum_split (f : Fin n → K) : ∑ q, f q = ∑ j, f (rep j) + ∑ i, f (nonrep i) := by
  rw [Fintype.sum_equiv h.equiv f (fun s => f (h.equiv.symm s)) (fun q => by simp),
    Fintype.sum_sum_type]
  rfl

/-- A product of powers with dimension 1 and exponent 0 on every other quantity is trivial. -/
theorem eq_zero_of {w : Fin n → K} (hw : ∀ b, ∑ q, D b q * w q = 0)
    (hn : ∀ l, w (nonrep l) = 0) : w = 0 := by
  have hr : ∀ j, w (rep j) = 0 := by
    intro j
    have h0 : ∑ b, L j b * ∑ q, D b q * w q = 0 := by simp [hw]
    simp only [mul_sum] at h0
    rw [sum_comm] at h0
    rw [h.sum_split] at h0
    simp only [hn, mul_zero, sum_const_zero, add_zero] at h0
    have h1 : ∑ j', ∑ b, L j b * (D b (rep j') * w (rep j')) =
        ∑ j', (if j = j' then 1 else 0) * w (rep j') := by
      refine sum_congr rfl fun j' _ => ?_
      rw [← h.left j j', sum_mul]
      exact sum_congr rfl fun b _ => by ring
    rw [h1] at h0
    simpa using h0
  funext q
  cases hq : side q with
  | inl j => rw [← h.side_rep q j hq]; exact hr j
  | inr i => rw [← h.side_nonrep q i hq]; exact hn i

/-- **The groups span the dimensionless products**: a product `∏ q ^ v q` of dimension 1 is
`∏ i, (group i) ^ c i` with `c i = ∑ l, v (nonrep l) · N l i`. -/
theorem span {v : Fin n → K} (hv : ∀ b, ∑ q, D b q * v q = 0) :
    v = fun q => ∑ i, (∑ l, v (nonrep l) * N l i) * G i q := by
  have hz := h.eq_zero_of (w := fun q => v q - ∑ i, (∑ l, v (nonrep l) * N l i) * G i q)
    (fun b => by
      simp only [mul_sub, sum_sub_distrib, hv, zero_sub, neg_eq_zero, mul_sum]
      rw [sum_comm]
      refine sum_eq_zero fun i _ => ?_
      have := h.dimless i b
      calc ∑ q, D b q * ((∑ l, v (nonrep l) * N l i) * G i q)
          = (∑ l, v (nonrep l) * N l i) * ∑ q, D b q * G i q := by
            rw [mul_sum]; exact sum_congr rfl fun q _ => by ring
        _ = 0 := by rw [this, mul_zero])
    (fun l' => by
      simp only [sub_eq_zero]
      have : ∑ i, (∑ l, v (nonrep l) * N l i) * G i (nonrep l') =
          ∑ l, v (nonrep l) * ∑ i, N l i * G i (nonrep l') := by
        simp only [sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => by ring
      rw [this]
      simp only [h.nm, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true])
  funext q
  have := congrFun hz q
  simp only [Pi.zero_apply, sub_eq_zero] at this
  exact this

/-- **The groups are independent**: no product of powers of the groups is 1 but the trivial
one. -/
theorem independent {c : Fin k → K} (hc : ∀ q, ∑ i, c i * G i q = 0) : c = 0 := by
  funext j
  have : c j = ∑ l, (∑ i, c i * G i (nonrep l)) * N l j := by
    simp only [sum_mul]
    rw [sum_comm]
    have : ∀ i, ∑ l, c i * G i (nonrep l) * N l j = c i * if i = j then 1 else 0 := by
      intro i; rw [← h.mn i j, mul_sum]; exact sum_congr rfl fun l _ => by ring
    simp only [this, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [this]
  simp [hc]

/-- **The Π theorem, in logarithms**: a function of the logarithms `y` of the quantities that
does not change when each `y q` moves by `∑ b, D b q · μ b` (a change of units) is a function of
the groups' logarithms `∑ q, G i q · y q` alone. -/
theorem pi_log {α : Type*} (f : (Fin n → K) → α)
    (hf : ∀ (μ : Fin m → K) (y : Fin n → K), f (fun q => y q + ∑ b, D b q * μ b) = f y) :
    ∃ F : (Fin k → K) → α, ∀ y, f y = F (fun i => ∑ q, G i q * y q) := by
  -- the point with the repeating quantities at 0 and the given group values
  let Ψ : (Fin k → K) → Fin n → K := fun p q => match side q with
    | .inl _ => 0
    | .inr l => ∑ j, N l j * p j
  refine ⟨fun p => f (Ψ p), fun y => ?_⟩
  have hΨr : ∀ p j, Ψ p (rep j) = 0 := fun p j => by simp [Ψ, h.rep_side j]
  have hΨn : ∀ p l, Ψ p (nonrep l) = ∑ j, N l j * p j := fun p l => by
    simp [Ψ, h.nonrep_side l]
  -- the groups of Ψ p are p
  have hG : ∀ p i, ∑ q, G i q * Ψ p q = p i := by
    intro p i
    rw [h.sum_split]
    simp only [hΨr, mul_zero, sum_const_zero, zero_add, hΨn, mul_sum]
    rw [sum_comm]
    have : ∀ j, ∑ l, G i (nonrep l) * (N l j * p j) = (if i = j then 1 else 0) * p j := by
      intro j; rw [← h.mn i j, sum_mul]; exact sum_congr rfl fun l _ => by ring
    simp only [this, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  set y' := Ψ (fun i => ∑ q, G i q * y q)
  set z : Fin n → K := fun q => y q - y' q
  have hz : ∀ i, ∑ q, G i q * z q = 0 := by
    intro i
    simp only [z, mul_sub, sum_sub_distrib, y', hG, sub_self]
  -- z is a change of units
  let μ : Fin m → K := fun b => ∑ j, L j b * z (rep j)
  have hμ : z = fun q => ∑ b, D b q * μ b := by
    set t : Fin n → K := fun q => ∑ b, D b q * μ b
    set u : Fin n → K := fun q => z q - t q
    have hur : ∀ j, u (rep j) = 0 := by
      intro j
      simp only [u, t, μ, sub_eq_zero, mul_sum]
      rw [sum_comm]
      have : ∀ j', ∑ b, D b (rep j) * (L j' b * z (rep j')) =
          (if j' = j then 1 else 0) * z (rep j') := by
        intro j'; rw [← h.left j' j, sum_mul]; exact sum_congr rfl fun b _ => by ring
      simp only [this, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    have hGt : ∀ i, ∑ q, G i q * t q = 0 := by
      intro i
      simp only [t, mul_sum]
      rw [sum_comm]
      refine sum_eq_zero fun b _ => ?_
      calc ∑ q, G i q * (D b q * μ b) = μ b * ∑ q, D b q * G i q := by
            rw [mul_sum]; exact sum_congr rfl fun q _ => by ring
        _ = 0 := by rw [h.dimless i b, mul_zero]
    have hGu : ∀ i, ∑ l, G i (nonrep l) * u (nonrep l) = 0 := by
      intro i
      have h1 : ∑ q, G i q * u q = 0 := by
        simp only [u, mul_sub, sum_sub_distrib, hz, hGt, sub_self]
      rw [h.sum_split] at h1
      simpa [hur] using h1
    have hun : ∀ l, u (nonrep l) = 0 := by
      intro l
      have : u (nonrep l) = ∑ i, N l i * ∑ l', G i (nonrep l') * u (nonrep l') := by
        simp only [mul_sum]
        rw [sum_comm]
        have : ∀ l', ∑ i, N l i * (G i (nonrep l') * u (nonrep l')) =
            (if l = l' then 1 else 0) * u (nonrep l') := by
          intro l'; rw [← h.nm l l', sum_mul]; exact sum_congr rfl fun i _ => by ring
        simp only [this, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
      rw [this]; simp [hGu]
    funext q
    have hu0 : u q = 0 := by
      cases hq : side q with
      | inl j => rw [← h.side_rep q j hq]; exact hur j
      | inr i => rw [← h.side_nonrep q i hq]; exact hun i
    simpa [u, sub_eq_zero] using hu0
  have hy : y = fun q => y' q + ∑ b, D b q * μ b := by
    funext q
    have := congrFun hμ q
    simp only [z] at this
    rw [← this]; ring
  have e1 := hf μ y'
  rw [← hy] at e1
  exact e1

end Facts

end Algebra

/-! ### The checked set of groups -/

namespace PiSet

variable (P : PiSet)

/-- The facts of a checked set of groups, over the rationals cast into a field `K` of
characteristic zero. -/
theorem facts {K : Type*} [Field K] [CharZero K] (h : P.okB = true) :
    Facts (fun b q => (P.D b q : K)) (fun i q => (P.G i q : K)) P.rep P.nonrep P.side
      (fun i b => (P.L i b : K)) (fun i j => (P.N i j : K)) := by
  simp only [okB, sideOkB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hd, hl⟩, hmn⟩, hnm⟩, ⟨⟨hs1, hs2⟩, hs3⟩⟩ := h
  refine ⟨fun i b => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_, fun q j hq => ?_,
    fun q i hq => ?_, hs2, hs3⟩
  · have := hd i b
    simp only [dimOf, sumFin_eq] at this
    exact_mod_cast this
  · have := hl i j
    simp only [sumFin_eq, delta_eq] at this
    have h' : ((∑ b, P.L i b * P.D b (P.rep j) : ℚ) : K) = ((if i = j then 1 else 0 : ℚ) : K) :=
      by rw [this]
    push_cast at h'
    rw [h']
    split_ifs <;> simp
  · have := hmn i j
    simp only [sumFin_eq, delta_eq] at this
    have h' : ((∑ l, P.G i (P.nonrep l) * P.N l j : ℚ) : K) =
        ((if i = j then 1 else 0 : ℚ) : K) := by rw [this]
    push_cast at h'
    rw [h']
    split_ifs <;> simp
  · have := hnm i j
    simp only [sumFin_eq, delta_eq] at this
    have h' : ((∑ l, P.N i l * P.G l (P.nonrep j) : ℚ) : K) =
        ((if i = j then 1 else 0 : ℚ) : K) := by rw [this]
    push_cast at h'
    rw [h']
    split_ifs <;> simp
  · have := hs1 q; rw [hq] at this; simpa using this
  · have := hs1 q; rw [hq] at this; simpa using this

/-- **The groups span the dimensionless products** (over the rationals): if `∏ q ^ v q` has
dimension 1, then `v = ∑ i, coef v i · G i`, that is `∏ q ^ v q = ∏ i, (group i) ^ coef v i`. -/
theorem span (h : P.okB = true) {v : Fin P.n → ℚ} (hv : ∀ b, ∑ q, P.D b q * v q = 0) :
    ∀ q, v q = ∑ i, P.coef v i * P.G i q := by
  have := (P.facts (K := ℚ) h).span hv
  intro q
  have hq := congrFun this q
  simp only [Rat.cast_id] at hq
  rw [hq]
  simp only [coef, sumFin_eq]

/-- **The groups are independent** (over the rationals): a product of powers of the groups is 1
only when every power is 0. -/
theorem independent (h : P.okB = true) {c : Fin P.k → ℚ}
    (hc : ∀ q, ∑ i, c i * P.G i q = 0) : c = 0 :=
  (P.facts (K := ℚ) h).independent (by simpa using hc)

/-- The values of the quantities after a change of units: base unit `b` scaled by `λ b > 0`, a
quantity of dimension `∏ b ^ D b q` is multiplied by `∏ b, λ b ^ D b q`. -/
noncomputable def rescale (lam : Fin P.m → ℝ) (x : Fin P.n → ℝ) : Fin P.n → ℝ :=
  fun q => x q * ∏ b, lam b ^ (P.D b q : ℝ)

/-- The value of group `i` for the values `x` of the quantities: `∏ q, x q ^ G i q`. -/
noncomputable def groupValue (i : Fin P.k) (x : Fin P.n → ℝ) : ℝ := ∏ q, x q ^ (P.G i q : ℝ)

theorem log_groupValue {x : Fin P.n → ℝ} (hx : ∀ q, 0 < x q) (i : Fin P.k) :
    Real.log (P.groupValue i x) = ∑ q, (P.G i q : ℝ) * Real.log (x q) := by
  rw [groupValue, Real.log_prod (fun q _ => (Real.rpow_pos_of_pos (hx q) _).ne')]
  exact sum_congr rfl fun q _ => Real.log_rpow (hx q) _

theorem groupValue_pos {x : Fin P.n → ℝ} (hx : ∀ q, 0 < x q) (i : Fin P.k) :
    0 < P.groupValue i x :=
  prod_pos fun q _ => Real.rpow_pos_of_pos (hx q) _

theorem log_rescale {lam : Fin P.m → ℝ} (hlam : ∀ b, 0 < lam b) {x : Fin P.n → ℝ}
    (hx : ∀ q, 0 < x q) (q : Fin P.n) :
    Real.log (P.rescale lam x q) = Real.log (x q) + ∑ b, (P.D b q : ℝ) * Real.log (lam b) := by
  rw [rescale, Real.log_mul (hx q).ne'
    (prod_pos fun b _ => Real.rpow_pos_of_pos (hlam b) _).ne',
    Real.log_prod (fun b _ => (Real.rpow_pos_of_pos (hlam b) _).ne')]
  congr 1
  exact sum_congr rfl fun b _ => Real.log_rpow (hlam b) _

theorem rescale_pos {lam : Fin P.m → ℝ} (hlam : ∀ b, 0 < lam b) {x : Fin P.n → ℝ}
    (hx : ∀ q, 0 < x q) (q : Fin P.n) : 0 < P.rescale lam x q :=
  mul_pos (hx q) (prod_pos fun b _ => Real.rpow_pos_of_pos (hlam b) _)

/-- **A group's value does not depend on the units**: changing every base unit by a positive
factor leaves the value of each group of a checked set unchanged. -/
theorem group_invariant (h : P.okB = true) {lam : Fin P.m → ℝ} (hlam : ∀ b, 0 < lam b)
    {x : Fin P.n → ℝ} (hx : ∀ q, 0 < x q) (i : Fin P.k) :
    P.groupValue i (P.rescale lam x) = P.groupValue i x := by
  have hf := P.facts (K := ℝ) h
  refine Real.log_injOn_pos (P.groupValue_pos (P.rescale_pos hlam hx) i)
    (P.groupValue_pos hx i) ?_
  rw [P.log_groupValue (P.rescale_pos hlam hx), P.log_groupValue hx]
  simp only [P.log_rescale hlam hx, mul_add, sum_add_distrib, add_eq_left, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun b _ => ?_
  calc ∑ q, (P.G i q : ℝ) * ((P.D b q : ℝ) * Real.log (lam b))
      = Real.log (lam b) * ∑ q, (P.D b q : ℝ) * (P.G i q : ℝ) := by
        rw [mul_sum]; exact sum_congr rfl fun q _ => by ring
    _ = 0 := by rw [hf.dimless i b, mul_zero]

/-- **Buckingham's Π theorem.** For a checked set of groups: any function `f` of the positive
quantities that is unchanged by every change of units (each base unit scaled by a positive
factor) is a function of the values of the groups alone: `f x = F (group values of x)`. So a
relation between the `n` quantities is a relation between the `k` groups. -/
theorem pi_theorem (h : P.okB = true) {α : Type*} (f : (Fin P.n → ℝ) → α)
    (hf : ∀ lam : Fin P.m → ℝ, (∀ b, 0 < lam b) → ∀ x : Fin P.n → ℝ, (∀ q, 0 < x q) →
      f (P.rescale lam x) = f x) :
    ∃ F : (Fin P.k → ℝ) → α, ∀ x : Fin P.n → ℝ, (∀ q, 0 < x q) →
      f x = F (fun i => P.groupValue i x) := by
  have hfa := P.facts (K := ℝ) h
  -- f in logarithms
  let g : (Fin P.n → ℝ) → α := fun y => f (fun q => Real.exp (y q))
  have hg : ∀ (μ : Fin P.m → ℝ) (y : Fin P.n → ℝ),
      g (fun q => y q + ∑ b, (P.D b q : ℝ) * μ b) = g y := by
    intro μ y
    have := hf (fun b => Real.exp (μ b)) (fun b => Real.exp_pos _) (fun q => Real.exp (y q))
      (fun q => Real.exp_pos _)
    dsimp only [g]
    rw [← this]
    congr 1
    funext q
    simp only [rescale]
    rw [Real.exp_add, Real.exp_sum]
    congr 1
    refine prod_congr rfl fun b _ => ?_
    rw [← Real.exp_mul, mul_comm (μ b)]
  obtain ⟨F, hF⟩ := hfa.pi_log g hg
  refine ⟨fun p => F (fun i => Real.log (p i)), fun x hx => ?_⟩
  have hx' : x = fun q => Real.exp (Real.log (x q)) := by
    funext q; rw [Real.exp_log (hx q)]
  have := hF (fun q => Real.log (x q))
  simp only [g] at this
  rw [← hx'] at this
  rw [this]
  congr 1
  funext i
  rw [P.log_groupValue hx]

/-! ### Values of groups, exactly -/

theorem qzpow_eq (x : ℚ) (z : ℤ) : qzpow x z = x ^ z := by
  unfold qzpow
  split_ifs with hz
  · rw [← zpow_natCast, Int.toNat_of_nonneg hz]
  · rw [← zpow_natCast, ← zpow_neg]
    congr 1
    omega

/-- **The exact value of a group to a power**: for positive rational values of the quantities,
the group's value to the power `d` is the rational `powVal` (when `d` clears the denominators of
its exponents). -/
theorem groupValue_pow {i : Fin P.k} {d : Nat} (hd : P.intPowB i d = true) {x : Fin P.n → ℚ}
    (hx : ∀ q, 0 < x q) :
    P.groupValue i (fun q => (x q : ℝ)) ^ d = (P.powVal i d x : ℝ) := by
  simp only [intPowB, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at hd
  rw [groupValue, ← Finset.prod_pow, powVal, ← Fin.prod_univ_def, Rat.cast_prod]
  refine prod_congr rfl fun q _ => ?_
  have hq : (0 : ℝ) ≤ x q := by exact_mod_cast (hx q).le
  rw [qzpow_eq, Rat.cast_zpow, ← Real.rpow_natCast, ← Real.rpow_mul hq, ← Real.rpow_intCast]
  congr 1
  have h1 : (((d : ℚ) * P.G i q).num : ℚ) = (d : ℚ) * P.G i q :=
    Rat.intCast_num_of_den_eq_one (hd q)
  have h2 : ((((d : ℚ) * P.G i q).num : ℤ) : ℝ) = (d : ℝ) * (P.G i q : ℝ) := by
    rw [← Rat.cast_intCast, h1]; push_cast; ring
  rw [h2]; ring

/-- A lower bound on a group's value from its exact power: `lo ^ d ≤ powVal` gives
`lo ≤ group value` (`lo ≥ 0`, `d > 0`). -/
theorem le_groupValue {i : Fin P.k} {d : Nat} (hd : P.intPowB i d = true) (hd0 : d ≠ 0)
    {x : Fin P.n → ℚ} (hx : ∀ q, 0 < x q) {lo : ℚ} (hlo : 0 ≤ lo)
    (hc : lo ^ d ≤ P.powVal i d x) : (lo : ℝ) ≤ P.groupValue i (fun q => (x q : ℝ)) := by
  have hpos := P.groupValue_pos (x := fun q => (x q : ℝ)) (fun q => by exact_mod_cast hx q) i
  rw [← pow_le_pow_iff_left₀ (by exact_mod_cast hlo) hpos.le hd0, P.groupValue_pow hd hx]
  exact_mod_cast hc

/-- An upper bound on a group's value from its exact power: `powVal ≤ hi ^ d` gives
`group value ≤ hi` (`hi ≥ 0`, `d > 0`). -/
theorem groupValue_le {i : Fin P.k} {d : Nat} (hd : P.intPowB i d = true) (hd0 : d ≠ 0)
    {x : Fin P.n → ℚ} (hx : ∀ q, 0 < x q) {hi : ℚ} (hhi : 0 ≤ hi)
    (hc : P.powVal i d x ≤ hi ^ d) : P.groupValue i (fun q => (x q : ℝ)) ≤ (hi : ℝ) := by
  have hpos := P.groupValue_pos (x := fun q => (x q : ℝ)) (fun q => by exact_mod_cast hx q) i
  rw [← pow_le_pow_iff_left₀ hpos.le (by exact_mod_cast hhi) hd0, P.groupValue_pow hd hx]
  exact_mod_cast hc

/-- Equal exact powers give equal group values. -/
theorem groupValue_eq_of_pow {i : Fin P.k} {d : Nat} (hd : P.intPowB i d = true) (hd0 : d ≠ 0)
    {x y : Fin P.n → ℚ} (hx : ∀ q, 0 < x q) (hy : ∀ q, 0 < y q)
    (hc : P.powVal i d x = P.powVal i d y) :
    P.groupValue i (fun q => (x q : ℝ)) = P.groupValue i (fun q => (y q : ℝ)) := by
  have hpx := P.groupValue_pos (x := fun q => (x q : ℝ)) (fun q => by exact_mod_cast hx q) i
  have hpy := P.groupValue_pos (x := fun q => (y q : ℝ)) (fun q => by exact_mod_cast hy q) i
  rw [← pow_left_inj₀ hpx.le hpy.le hd0, P.groupValue_pow hd hx, P.groupValue_pow hd hy, hc]

/-- A group in which a quantity has exponent 0 does not depend on its value. -/
theorem groupValue_update {i : Fin P.k} {T : Fin P.n} (hT : P.G i T = 0) (x : Fin P.n → ℝ)
    (y : ℝ) : P.groupValue i (Function.update x T y) = P.groupValue i x := by
  refine prod_congr rfl fun q _ => ?_
  by_cases hq : q = T
  · subst hq; simp [hT]
  · rw [Function.update_of_ne hq]

/-! ### Scale models -/

/-- **The prediction of a scale model.** The physics is assumed to be a relation between the
groups in which group `t` (the one holding the measured quantity `T`) is a function `Φ` of the
groups `S` (the matched ones). If the model `xm` and the prototype `xp` have equal values of the
groups of `S`, and `pred` is the value of `T` that gives the prototype the model's value of
group `t`, then the prototype's `T` is `pred`. -/
theorem predict {t : Fin P.k} {T : Fin P.n} (hT : P.G t T ≠ 0) {S : Finset (Fin P.k)}
    {xm xp : Fin P.n → ℝ} (hxm : ∀ q, 0 < xm q) (hxp : ∀ q, 0 < xp q) {pred : ℝ}
    (hpred : 0 < pred) (hm : ∀ i ∈ S, P.groupValue i xm = P.groupValue i xp)
    (hp : P.groupValue t (Function.update xp T pred) = P.groupValue t xm)
    (Φ : (S → ℝ) → ℝ)
    (hlaw : ∀ x : Fin P.n → ℝ, (∀ q, 0 < x q) → P.groupValue t x = Φ (fun i => P.groupValue i x)) :
    xp T = pred := by
  have e1 : P.groupValue t xp = P.groupValue t xm := by
    rw [hlaw xp hxp, hlaw xm hxm]
    congr 1
    funext i
    exact (hm i i.property).symm
  have hu : ∀ q, 0 < Function.update xp T pred q := by
    intro q
    by_cases hq : q = T
    · subst hq; simpa using hpred
    · rw [Function.update_of_ne hq]; exact hxp q
  have e2 := congrArg Real.log (e1.trans hp.symm)
  rw [P.log_groupValue hxp, P.log_groupValue hu, ← add_sum_erase _ _ (mem_univ T),
    ← add_sum_erase _ _ (mem_univ T)] at e2
  have e3 : ∑ q ∈ univ.erase T, (P.G t q : ℝ) * Real.log (xp q) =
      ∑ q ∈ univ.erase T, (P.G t q : ℝ) * Real.log (Function.update xp T pred q) := by
    refine sum_congr rfl fun q hq => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hq)]
  rw [e3, Function.update_self, add_left_inj] at e2
  have hG : (P.G t T : ℝ) ≠ 0 := by exact_mod_cast hT
  have e4 : Real.log (xp T) = Real.log pred := mul_left_cancel₀ hG e2
  exact Real.log_injOn_pos (hxp T) hpred e4

end PiSet

/-! ### Normalized equations -/

namespace NormEq

variable (E : NormEq)

/-- The value of the equation's left side for the values `x` of the quantities. -/
noncomputable def lhs (x : Fin E.n → ℝ) : ℝ := ∑ t, (E.c t : ℝ) * ∏ q, x q ^ E.a t q

/-- The scale of quantity `q` for the reference values `ρ`: `∏ j, ρ j ^ e q j`. -/
noncomputable def scale (ρ : Fin E.p → ℝ) (q : Fin E.n) : ℝ := ∏ j, ρ j ^ (E.e q j : ℝ)

/-- The reference scale: `sNum · ∏ j, ρ j ^ sExp j`. -/
noncomputable def refScale (ρ : Fin E.p → ℝ) : ℝ := (E.sNum : ℝ) * ∏ j, ρ j ^ (E.sExp j : ℝ)

/-- The normalized left side, in the dimensionless values `xs`: `∑ₜ κ t · ∏ ρ ^ g t ·
∏ xs ^ a t`. -/
noncomputable def normLhs (ρ : Fin E.p → ℝ) (xs : Fin E.n → ℝ) : ℝ :=
  ∑ t, (E.κ t : ℝ) * (∏ j, ρ j ^ (E.g t j : ℝ)) * ∏ q, xs q ^ E.a t q

/-- A product of scales to integer powers is the product of the references to the summed
exponents. -/
theorem prod_scale_zpow {ρ : Fin E.p → ℝ} (hρ : ∀ j, 0 < ρ j) (t : Fin E.T) :
    ∏ q, E.scale ρ q ^ E.a t q = ∏ j, ρ j ^ (∑ q, (E.a t q : ℝ) * (E.e q j : ℝ)) := by
  simp only [scale]
  have : ∀ q, (∏ j, ρ j ^ (E.e q j : ℝ)) ^ E.a t q =
      ∏ j, ρ j ^ ((E.a t q : ℝ) * (E.e q j : ℝ)) := by
    intro q
    rw [← prod_zpow]
    refine prod_congr rfl fun j _ => ?_
    rw [← Real.rpow_intCast, ← Real.rpow_mul (hρ j).le, mul_comm]
  simp only [this]
  rw [prod_comm]
  exact prod_congr rfl fun j _ => (Real.rpow_sum_of_pos (hρ j) _ _).symm

/-- **The equation is the reference scale times its normalized form**, for positive references
and any dimensionless values `xs`, when the normalization checks: with `x q = scale q · xs q`,
`lhs x = refScale · normLhs xs`. -/
theorem lhs_eq (h : E.okB = true) {ρ : Fin E.p → ℝ} (hρ : ∀ j, 0 < ρ j)
    (xs : Fin E.n → ℝ) :
    E.lhs (fun q => E.scale ρ q * xs q) = E.refScale ρ * E.normLhs ρ xs := by
  simp only [okB, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_finRange,
    true_implies, beq_iff_eq] at h
  obtain ⟨hs, ht⟩ := h
  simp only [lhs, normLhs, refScale, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  obtain ⟨hκ, hg⟩ := ht t
  simp only [mul_zpow, prod_mul_distrib, E.prod_scale_zpow hρ t]
  have hgj : ∀ j, (E.g t j : ℝ) = (∑ q, (E.a t q : ℝ) * (E.e q j : ℝ)) - (E.sExp j : ℝ) := by
    intro j
    have := hg j
    simp only [sumFin_eq] at this
    rw [this]; push_cast; ring
  have hsum : ∀ j, ρ j ^ (∑ q, (E.a t q : ℝ) * (E.e q j : ℝ)) =
      ρ j ^ (E.sExp j : ℝ) * ρ j ^ (E.g t j : ℝ) := by
    intro j
    rw [← Real.rpow_add (hρ j), hgj j]; ring_nf
  simp only [hsum, prod_mul_distrib, hκ]
  have hs' : (E.sNum : ℝ) ≠ 0 := by exact_mod_cast hs
  push_cast
  field_simp

/-- **An equation holds exactly when its normalized form does**: for positive references whose
reference scale is nonzero (`sNum ≠ 0` is checked; the powers of positive references are
positive), and any dimensionless values `xs`, `lhs (scale · xs) = 0 ↔ normLhs xs = 0`. -/
theorem normalized_iff (h : E.okB = true) {ρ : Fin E.p → ℝ} (hρ : ∀ j, 0 < ρ j)
    (xs : Fin E.n → ℝ) :
    E.lhs (fun q => E.scale ρ q * xs q) = 0 ↔ E.normLhs ρ xs = 0 := by
  have hs : E.sNum ≠ 0 := by
    simp only [okB, Bool.and_eq_true, bne_iff_ne] at h; exact h.1
  have hS : E.refScale ρ ≠ 0 := by
    refine mul_ne_zero (by exact_mod_cast hs) (prod_pos fun j _ => ?_).ne'
    exact Real.rpow_pos_of_pos (hρ j) _
  rw [E.lhs_eq h hρ, mul_eq_zero, or_iff_right hS]

end NormEq

end Dimensional

end Englib
