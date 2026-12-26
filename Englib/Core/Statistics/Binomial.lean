/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Elementary.ExpInt
public import Englib.Core.Statistics.Binomial.Defs
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Binomial tails: failures in independent trials

`n` independent trials each fail with the same probability `p`; the number of failures follows
the binomial distribution `Bin(n, p)` (Mathlib's `ProbabilityTheory.binomial`). This file
computes the probability of at most `k` failures exactly (`binomCdf`, a finite sum of fractions)
and proves that it **decreases as `p` grows** (`binomial_Iic_antitone`). This monotonicity turns
one exact computation at a single value of `p` into a statement about every `p` beyond it:

* a **failure probability bound** from tests: if at most `k` failures in `n` trials has
  probability at most `α` when the failure probability is `pᵤ`, it has probability at most `α`
  for every failure probability `p ≥ pᵤ` (`binomial_Iic_le_of_le`): observing at most `k`
  failures rejects every `p ≥ pᵤ` at level `α`, so `pᵤ` is an upper confidence bound at level
  `1 − α` (the one-sided Clopper–Pearson bound when `pᵤ` is the least such value);
* an **acceptance sampling plan** (accept a lot when a sample of `n` items has at most `c`
  defective ones): the probability of acceptance is at least `1 − α` for every defect rate up
  to `p₁` and at most `β` for every rate from `p₂` on, once both are checked at `p₁` and `p₂`.

## Main definitions

* `Statistics.binomCdf n k p`: `P(X ≤ k)` for `X ~ Bin(n, p)`, as a fraction (the checker's).
* `Statistics.pmf`, `Statistics.cdf`: the same probabilities in any field.

## Main statements

* `Statistics.cdf_le_binomCdfUp`: the bound in integers that checkers use for large samples.
* `Statistics.binomial_Iic`: Mathlib's `Bin(n, p)` gives `{0, …, k}` the probability `cdf`.
* `Statistics.cdf_antitone`, `Statistics.binomial_Iic_antitone`: **the probability of at most
  `k` failures decreases as the failure probability grows.**
* `Statistics.binomial_Iic_le_of_le`, `Statistics.le_binomial_Iic_of_le`: one exact value at
  `pᵤ` bounds every `p` beyond it.

## Implementation notes

The monotonicity is proved by induction on `n` from the recurrence
`P(Xₙ₊₁ ≤ k + 1) = (1 − p) P(Xₙ ≤ k + 1) + p P(Xₙ ≤ k)`, without derivatives. The model is the
binomial one: independent trials with one failure probability. That the trials are independent
and alike, and that a sample is drawn at random (with replacement, or from a lot large enough
that the binomial model is close to the hypergeometric one), is evidence, not proved.

## Tags

binomial distribution, confidence bound, Clopper–Pearson, reliability demonstration, zero
failure test, acceptance sampling, operating characteristic

## Summary

- Contents: exact binomial tails `P(X ≤ k)`, their recurrence, Mathlib's binomial distribution
- Results: **`P(X ≤ k)` decreases as the failure probability grows**, so one exact value bounds
  every failure probability beyond it
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Finset
open scoped unitInterval

namespace Englib

namespace Statistics

/-- `choose` is the binomial coefficient. -/
theorem choose_eq (n k : ℕ) : choose n k = n.choose k := by
  induction k with
  | zero => simp [choose]
  | succ k ih =>
    rw [choose, ih]
    exact Nat.div_eq_of_eq_mul_left (by omega) (Nat.choose_succ_right_eq n k).symm

section Field

variable {K : Type*} [Field K]

/-- The probability of exactly `i` failures in `n` trials, each failing with probability `p`:
`C(n, i) p^i (1 − p)^(n − i)`, in any field. -/
def pmf (n i : ℕ) (p : K) : K := n.choose i * p ^ i * (1 - p) ^ (n - i)

/-- The probability of at most `k` failures in `n` trials: `Σ_{i ≤ k} pmf n i p`. -/
def cdf (n k : ℕ) (p : K) : K := ∑ i ∈ range (k + 1), pmf n i p

/-- The checker's `binomPmf` is `pmf`. -/
theorem binomPmf_eq (n i : ℕ) (p : ℚ) : binomPmf n i p = pmf n i p := by
  simp only [binomPmf, pmf, choose_eq]

/-- The checker's `binomCdf` is `cdf`. -/
theorem binomCdf_eq (n k : ℕ) (p : ℚ) : binomCdf n k p = cdf n k p := by
  simp only [binomCdf, cdf, Fin.sum_ofFn, binomPmf_eq, Finset.sum_range]

/-- One more trial, failing or not (Pascal's rule). -/
theorem pmf_succ (n i : ℕ) (p : K) :
    pmf (n + 1) (i + 1) p = (1 - p) * pmf n (i + 1) p + p * pmf n i p := by
  unfold pmf
  rw [Nat.choose_succ_succ, Nat.add_sub_add_right, pow_succ p i]
  push_cast
  rcases Nat.lt_or_ge i n with h | h
  · have e : n - i = n - (i + 1) + 1 := by omega
    rw [e, pow_succ]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < i + 1)]
    simp
    ring

/-- One more trial, no failure allowed. -/
theorem cdf_succ_zero (n : ℕ) (p : K) : cdf (n + 1) 0 p = (1 - p) * cdf n 0 p := by
  simp [cdf, pmf, pow_succ']

/-- **The recurrence**: `P(Xₙ₊₁ ≤ k + 1) = (1 − p) P(Xₙ ≤ k + 1) + p P(Xₙ ≤ k)`. -/
theorem cdf_succ_succ (n k : ℕ) (p : K) :
    cdf (n + 1) (k + 1) p = (1 - p) * cdf n (k + 1) p + p * cdf n k p := by
  have hz := cdf_succ_zero n p
  simp only [cdf, zero_add, range_one, sum_singleton] at hz
  unfold cdf
  rw [sum_range_succ' _ (k + 1), sum_range_succ' (fun i => pmf n i p) (k + 1), hz,
    sum_congr rfl fun i _ => pmf_succ n i p, sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  ring

/-- The probability is the same number in the rational and the real numbers. -/
theorem cdf_cast (n k : ℕ) (p : ℚ) : ((cdf n k p : ℚ) : ℝ) = cdf n k (p : ℝ) := by
  unfold cdf pmf
  push_cast
  simp

end Field

section Order

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {p q : K}

/-- A probability `pmf` is never negative, for `0 ≤ p ≤ 1`. -/
theorem pmf_nonneg (n i : ℕ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ pmf n i p := by
  have : 0 ≤ 1 - p := by linarith
  unfold pmf
  positivity

/-- `P(X ≤ k) ≤ P(X ≤ k + 1)`. -/
theorem cdf_le_succ (n k : ℕ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : cdf n k p ≤ cdf n (k + 1) p := by
  unfold cdf
  rw [sum_range_succ _ (k + 1)]
  linarith [pmf_nonneg n (k + 1) h0 h1]

/-- **`P(X ≤ k)` decreases as the failure probability grows**: for `0 ≤ p ≤ q ≤ 1`,
`P_q(X ≤ k) ≤ P_p(X ≤ k)`. By induction on `n`, from the recurrence. -/
theorem cdf_antitone (n k : ℕ) (h0 : 0 ≤ p) (hpq : p ≤ q) (h1 : q ≤ 1) :
    cdf n k q ≤ cdf n k p := by
  induction n generalizing k with
  | zero =>
    refine le_of_eq (sum_congr rfl fun i _ => ?_)
    rcases i with _ | i <;> simp [pmf]
  | succ n ih =>
    cases k with
    | zero =>
      rw [cdf_succ_zero, cdf_succ_zero]
      exact mul_le_mul (by linarith) (ih 0)
        (sum_nonneg fun i _ => pmf_nonneg n i (h0.trans hpq) h1) (by linarith)
    | succ k =>
      rw [cdf_succ_succ, cdf_succ_succ]
      have a := mul_le_mul_of_nonneg_left (ih (k + 1)) (show 0 ≤ 1 - q by linarith)
      have b := mul_le_mul_of_nonneg_left (ih k) (h0.trans hpq)
      have d : cdf n k p ≤ cdf n (k + 1) p := cdf_le_succ n k h0 (hpq.trans h1)
      nlinarith [mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr d)]

end Order

/-! ### The upper bound in integers -/

lemma le_cdivQ {a b : ℤ} (hb : 0 < b) : (a : ℚ) / b ≤ (ExpInt.cdiv a b : ℤ) := by
  exact_mod_cast ExpInt.le_cdiv (a := a) hb

lemma powUp_spec {one x : ℤ} {q : ℚ} (h1 : 0 < one) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hx : q ≤ (x : ℚ) / one) : ∀ f n : ℕ, q ^ n ≤ ((powUp one x f n : ℤ) : ℚ) / one
  | 0, n => by
    have : (one : ℚ) ≠ 0 := by exact_mod_cast h1.ne'
    rw [powUp, div_self this]; exact pow_le_one₀ hq0 hq1
  | f + 1, n => by
    have h1' : (0 : ℚ) < one := by exact_mod_cast h1
    have mul : ∀ (a b : ℤ) (u v : ℚ), 0 ≤ u → 0 ≤ v → u ≤ (a : ℚ) / one → v ≤ (b : ℚ) / one →
        u * v ≤ ((ExpInt.cdiv (a * b) one : ℤ) : ℚ) / one := fun a b u v hu hv ha hb => by
      have h := (div_le_div_iff_of_pos_right h1').2 (le_cdivQ (a := a * b) h1)
      refine le_trans ?_ h
      refine (mul_le_mul ha hb hv (hu.trans ha)).trans (le_of_eq ?_)
      push_cast; field_simp
    rw [powUp]
    split_ifs with hn hodd
    · rw [hn, pow_zero, div_self h1'.ne']
    · have ih := powUp_spec h1 hq0 hq1 hx f (n / 2)
      have hs := mul _ _ _ _ (by positivity) (by positivity) ih ih
      have := mul _ _ _ _ (by positivity) hq0 hs hx
      have e : q ^ n = q ^ (n / 2) * q ^ (n / 2) * q := by
        rw [← pow_add, ← pow_succ]; congr 1; omega
      rw [e]; exact this
    · have ih := powUp_spec h1 hq0 hq1 hx f (n / 2)
      have hs := mul _ _ _ _ (by positivity) (by positivity) ih ih
      have e : q ^ n = q ^ (n / 2) * q ^ (n / 2) := by rw [← pow_add]; congr 1; omega
      rw [e]; exact hs

/-- Each term from the one before. -/
lemma pmf_step {p : ℚ} (hp : p < 1) {n i : ℕ} (hi : i < n) :
    pmf n (i + 1) p = pmf n i p * ((n - i : ℕ) * p) / ((i + 1 : ℕ) * (1 - p)) := by
  have h1 : (1 - p) ≠ 0 := by linarith
  have h2 : ((i + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hc : (n.choose (i + 1) : ℚ) * (i + 1 : ℕ) = n.choose i * (n - i : ℕ) := by
    exact_mod_cast Nat.choose_succ_right_eq n i
  rw [eq_div_iff (mul_ne_zero h2 h1)]
  unfold pmf
  have e : n - i = n - (i + 1) + 1 := by omega
  have e2 : (1 - p) ^ (n - i) = (1 - p) ^ (n - (i + 1)) * (1 - p) := by rw [e, pow_succ]
  rw [e2, pow_succ p i]
  linear_combination (p ^ i * p * (1 - p) ^ (n - (i + 1)) * (1 - p)) * hc

lemma tailUp_spec {one a d : ℤ} {p : ℚ} (h1 : 0 < one) (hd : 0 < d) (hp0 : 0 ≤ p) (hp1 : p < 1)
    (had : p / (1 - p) = (a : ℚ) / d) (n : ℕ) : ∀ (k i : ℕ) (T S : ℤ), i + k ≤ n →
      pmf n i p ≤ (T : ℚ) / one → cdf n i p ≤ (S : ℚ) / one →
        cdf n (i + k) p ≤ ((tailUp n a d k i T S : ℤ) : ℚ) / one
  | 0, i, T, S, _, _, hS => by simpa [tailUp] using hS
  | k + 1, i, T, S, hn, hT, hS => by
    have h1' : (0 : ℚ) < one := by exact_mod_cast h1
    have hd' : (0 : ℚ) < d := by exact_mod_cast hd
    have hden : (0 : ℤ) < ((i + 1 : ℕ) : ℤ) * d := by positivity
    rw [tailUp, show i + (k + 1) = i + 1 + k by omega]
    dsimp only
    set T' := ExpInt.cdiv (T * (((n - i : ℕ) : ℤ) * a)) (((i + 1 : ℕ) : ℤ) * d) with hT'
    have hstep : pmf n (i + 1) p ≤ (T' : ℚ) / one := by
      have h := (div_le_div_iff_of_pos_right h1').2
        (le_cdivQ (a := T * (((n - i : ℕ) : ℤ) * a)) hden)
      refine le_trans ?_ h
      have hr : 0 ≤ ((n - i : ℕ) : ℚ) * (p / (1 - p)) / (i + 1 : ℕ) := by
        have : 0 ≤ p / (1 - p) := div_nonneg hp0 (by linarith)
        positivity
      have e1 : pmf n (i + 1) p =
          pmf n i p * (((n - i : ℕ) : ℚ) * (p / (1 - p)) / (i + 1 : ℕ)) := by
        rw [pmf_step hp1 (by omega)]
        have : (1 - p) ≠ 0 := by linarith
        field_simp
      rw [e1]
      refine (mul_le_mul_of_nonneg_right hT hr).trans (le_of_eq ?_)
      rw [had]
      push_cast
      field_simp
    refine tailUp_spec h1 hd hp0 hp1 had n k (i + 1) T' (S + T') (by omega) hstep ?_
    unfold cdf at hS ⊢
    rw [sum_range_succ _ (i + 1), Int.cast_add, add_div]
    exact add_le_add hS hstep

/-- **The probability is at most the bound computed with integers.** -/
theorem cdf_le_binomCdfUp (n k : ℕ) (p : ℚ) : cdf n k p ≤ binomCdfUp n k p := by
  unfold binomCdfUp
  split_ifs with h
  · obtain ⟨h0, hp1, hk⟩ := h
    dsimp only
    set one : ℤ := 2 ^ tailBits n p with hone
    have h1 : 0 < one := by positivity
    have h1' : (0 : ℚ) < one := by exact_mod_cast h1
    have hden : (0 : ℚ) < p.den := by exact_mod_cast p.den_pos
    have hpe : p = (p.num : ℚ) / p.den := (Rat.num_div_den p).symm
    have hd : (0 : ℤ) < p.den - p.num := by
      have h2 : (p.num : ℚ) < p.den := by
        rw [hpe, div_lt_one hden] at hp1; exact_mod_cast hp1
      have : p.num < p.den := by exact_mod_cast h2
      linarith
    have hq : 1 - p = ((p.den - p.num : ℤ) : ℚ) / p.den := by
      conv_lhs => rw [hpe]
      push_cast; field_simp
    have hx : 1 - p ≤ ((ExpInt.cdiv ((p.den - p.num) * one) p.den : ℤ) : ℚ) / one := by
      have h2 := (div_le_div_iff_of_pos_right h1').2
        (le_cdivQ (a := ((p.den : ℤ) - p.num) * one) (b := p.den) (by exact_mod_cast p.den_pos))
      refine le_trans (le_of_eq ?_) h2
      rw [hq]; push_cast; field_simp
    have hpow := powUp_spec h1 (show (0 : ℚ) ≤ 1 - p by linarith) (by linarith) hx (n.log2 + 1) n
    have had : p / (1 - p) = (p.num : ℚ) / ((p.den - p.num : ℤ) : ℚ) := by
      rw [hq, div_div_eq_mul_div, Rat.mul_den_eq_num]
    have hT : pmf n 0 p ≤ ((powUp one (ExpInt.cdiv ((p.den - p.num) * one) p.den)
        (n.log2 + 1) n : ℤ) : ℚ) / one := by simpa [pmf] using hpow
    have := tailUp_spec h1 hd h0 hp1 had n k 0 _ _ (by omega) hT (by simpa [cdf] using hT)
    rw [Nat.zero_add] at this
    exact this
  · rw [binomCdf_eq]

/-- **What `tailOk` proves**: the probability of at most `k` failures is at most `α`. -/
theorem cdf_le_of_tailOk {n k : ℕ} {p α : ℚ} (h : tailOk n k p α = true) : cdf n k p ≤ α := by
  unfold tailOk at h
  split_ifs at h
  · rw [← binomCdf_eq]; exact of_decide_eq_true h
  · exact (cdf_le_binomCdfUp n k p).trans (of_decide_eq_true h)

/-- **Mathlib's binomial distribution gives `{0, …, k}` the probability `cdf n k p`.** -/
theorem binomial_Iic (n k : ℕ) (p : I) : Bin(n, p).real (Set.Iic k) = cdf n k (p : ℝ) := by
  rw [cdf, Nat.range_succ_eq_Iic, ← Finset.coe_Iic, ← sum_measureReal_singleton]
  exact sum_congr rfl fun i _ => binomial_real_singleton n i p

/-- **The probability of at most `k` failures decreases as the failure probability grows**, for
Mathlib's binomial distribution. -/
theorem binomial_Iic_antitone (n k : ℕ) {p q : I} (h : p ≤ q) :
    Bin(n, q).real (Set.Iic k) ≤ Bin(n, p).real (Set.Iic k) := by
  rw [binomial_Iic, binomial_Iic]
  exact cdf_antitone n k p.property.1 h q.property.2

/-- **One exact value bounds every larger failure probability**: if `P(X ≤ k) ≤ α` when the
failure probability is `pᵤ`, then `P(X ≤ k) ≤ α` for every failure probability `p ≥ pᵤ`. -/
theorem binomial_Iic_le_of_le {n k : ℕ} {pu : ℚ} {α : ℝ} (h0 : 0 ≤ pu)
    (h : ((binomCdf n k pu : ℚ) : ℝ) ≤ α) (p : I) (hp : (pu : ℝ) ≤ p) :
    Bin(n, p).real (Set.Iic k) ≤ α := by
  rw [binomial_Iic]
  rw [binomCdf_eq, cdf_cast] at h
  exact (cdf_antitone n k (by exact_mod_cast h0) hp p.property.2).trans h

/-- **One exact value bounds every smaller failure probability**: if `P(X ≤ k) ≥ a` when the
failure probability is `p₁`, then `P(X ≤ k) ≥ a` for every failure probability `p ≤ p₁`. -/
theorem le_binomial_Iic_of_le {n k : ℕ} {p1 : ℚ} {a : ℝ} (h1 : p1 ≤ 1)
    (h : a ≤ ((binomCdf n k p1 : ℚ) : ℝ)) (p : I) (hp : (p : ℝ) ≤ p1) :
    a ≤ Bin(n, p).real (Set.Iic k) := by
  rw [binomial_Iic]
  rw [binomCdf_eq, cdf_cast] at h
  exact h.trans (cdf_antitone n k p.property.1 hp (by exact_mod_cast h1))

end Statistics

end Englib
