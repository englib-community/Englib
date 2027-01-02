/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Reliability.ProofTest.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Nat.Choose.Sum

/-!
# How often redundant channels with proof tests are down

Safety functions are built from several equal channels (sensors, logic units, valves), of which
enough must work. Some dangerous failures show only at the next proof test, others are reported at
once by diagnostics, and some strike all channels together.

## Summary

- Contents: redundant channels, proof tests, diagnostics, common causes
- Results: **bounds from both sides on the average probability that the function is down**

## Method

Over one interval between proof tests, `0 ≤ t ≤ T`, one channel is down at time `t` with a
probability `q t` of at most `a t + b` (undetected failures since the last test, repairs and
restorations under way). The group is down when at least `r` of its `n` channels are, which has
probability at most `C(n, r) q^r`, or when a common failure has struck. The bounds are then
integrals of polynomials. From below only undetected failures are counted, with
`1 − exp (−x) ≥ x − x² / 2`.

## Main definitions

* `ProofTest.tail`: the probability that at least `r` of `n` independent channels are down.
* `ProofTest.Group`, `ProofTest.Group.upper`, `ProofTest.Group.lower`: a group and its bounds.

## Main statements

* `ProofTest.tail_le`, `ProofTest.le_tail`.
* `ProofTest.integral_affine_pow`: the average of `(a t + b)^r`.
* `ProofTest.Group.average_le`, `ProofTest.Group.le_average`.

## Field

ANZSRC 2020 `490510`
-/

@[expose] public section

open MeasureTheory intervalIntegral

namespace Englib.ProofTest

theorem binom_eq_choose : ∀ n k, binom n k = n.choose k
  | n, 0 => by cases n <;> simp [binom]
  | 0, k + 1 => by simp [binom]
  | n + 1, k + 1 => by
    rw [binom, binom_eq_choose n k, binom_eq_choose n (k + 1), Nat.choose_succ_succ']

/-- The probability that at least `r` of `n` independent channels are down, each with probability
`q`. -/
def tail (n r : ℕ) (q : ℝ) : ℝ := ∑ k ∈ Finset.Ico r (n + 1), q ^ k * (1 - q) ^ (n - k) * n.choose k

/-- At least `r` are down with probability at most `C(n, r) q^r`. -/
theorem tail_le {n r : ℕ} {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (hr : r ≤ n) :
    tail n r q ≤ n.choose r * q ^ r := by
  have h1' : (0 : ℝ) ≤ 1 - q := by linarith
  have shift : tail n r q = ∑ j ∈ Finset.range (n - r + 1),
      q ^ (r + j) * (1 - q) ^ (n - (r + j)) * n.choose (r + j) := by
    rw [tail, Finset.sum_Ico_eq_sum_range]
    congr 2
    omega
  have total : ∑ j ∈ Finset.range (n - r + 1), q ^ j * (1 - q) ^ (n - r - j) * (n - r).choose j
      = 1 := by
    rw [← add_pow]
    simp
  have step : ∀ j ∈ Finset.range (n - r + 1),
      q ^ (r + j) * (1 - q) ^ (n - (r + j)) * n.choose (r + j) ≤
        n.choose r * q ^ r * (q ^ j * (1 - q) ^ (n - r - j) * (n - r).choose j) := by
    intro j hj
    have hj' : j ≤ n - r := by simpa using Finset.mem_range_succ_iff.mp hj
    have count : n.choose (r + j) ≤ n.choose r * (n - r).choose j := by
      have e := Nat.choose_mul (n := n) (k := r + j) (s := r) (Nat.le_add_right r j)
      rw [Nat.add_sub_cancel_left] at e
      rw [← e]
      exact Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.le_add_right r j))
    have count' : (n.choose (r + j) : ℝ) ≤ n.choose r * (n - r).choose j := by
      exact_mod_cast count
    rw [Nat.sub_add_eq, pow_add]
    have pos : 0 ≤ q ^ r * q ^ j * (1 - q) ^ (n - r - j) := by positivity
    calc q ^ r * q ^ j * (1 - q) ^ (n - r - j) * n.choose (r + j)
        ≤ q ^ r * q ^ j * (1 - q) ^ (n - r - j) * (n.choose r * (n - r).choose j) :=
          mul_le_mul_of_nonneg_left count' pos
      _ = _ := by ring
  rw [shift]
  refine le_trans (Finset.sum_le_sum step) ?_
  rw [← Finset.mul_sum, total, mul_one]

/-- At least `r` are down at least as often as exactly `r` are. -/
theorem le_tail {n r : ℕ} {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (hr : r ≤ n) :
    n.choose r * q ^ r * (1 - q) ^ (n - r) ≤ tail n r q := by
  have h1' : (0 : ℝ) ≤ 1 - q := by linarith
  have := Finset.single_le_sum (s := Finset.Ico r (n + 1))
    (f := fun k => q ^ k * (1 - q) ^ (n - k) * n.choose k) (fun k _ => by positivity)
    (a := r) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
  rw [tail]
  linarith

/-- `1 − exp (−x)` is at least `x − x² / 2`. -/
theorem sub_sq_le_one_sub_exp {x : ℝ} (hx : 0 ≤ x) : x - x ^ 2 / 2 ≤ 1 - Real.exp (-x) := by
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 : (0 : ℝ) < 1 + x + x ^ 2 / 2 := by positivity
  have h3 : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
    rw [Real.exp_neg]
    refine le_trans (inv_anti₀ h2 h1) ?_
    rw [inv_le_iff_one_le_mul₀ h2]
    nlinarith [pow_nonneg hx 4]
  linarith

/-- The integral of `(a t + b)^r` over an interval between proof tests. -/
theorem integral_affine_pow (a b T : ℝ) (r : ℕ) :
    ∫ t in (0 : ℝ)..T, (a * t + b) ^ r =
      T * ∑ k ∈ Finset.range (r + 1), r.choose k * (a * T) ^ k * b ^ (r - k) / (k + 1) := by
  have e : (fun t => (a * t + b) ^ r) =
      fun t => ∑ k ∈ Finset.range (r + 1), a ^ k * b ^ (r - k) * r.choose k * t ^ k := by
    funext t
    rw [add_pow]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_pow]; ring
  rw [e, integral_finsetSum fun k _ => (by fun_prop : Continuous _).intervalIntegrable _ _,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]
  rw [zero_pow (Nat.succ_ne_zero k), sub_zero, mul_pow, pow_succ]
  ring

theorem cast_averagePower (r : ℕ) (x b : ℚ) :
    (averagePower r x b : ℝ) =
      ∑ k ∈ Finset.range (r + 1), r.choose k * (x : ℝ) ^ k * (b : ℝ) ^ (r - k) / (k + 1) := by
  have h : ∀ (f : ℕ → ℚ) (n : ℕ), ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
    intro f n
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]
  rw [averagePower, h]
  push_cast
  exact Finset.sum_congr rfl fun k _ => by rw [binom_eq_choose]

/-- The facts that `Group.ok` checks. -/
theorem Group.facts {g : Group} (h : g.ok = true) :
    1 ≤ g.needed ∧ g.needed ≤ g.channels ∧ 0 ≤ g.undetected ∧ 0 ≤ g.detected ∧ 0 ≤ g.beta ∧
      g.beta ≤ 1 ∧ 0 ≤ g.betaDetected ∧ g.betaDetected ≤ 1 ∧ 0 < g.interval ∧ 0 ≤ g.repair ∧
      0 ≤ g.restore := by
  simp only [Group.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

theorem Group.fails_le {g : Group} (h : g.ok = true) : g.fails ≤ g.channels := by
  obtain ⟨h1, h2, -⟩ := g.facts h
  unfold Group.fails
  omega

theorem Group.own_nonneg {g : Group} (h : g.ok = true) : 0 ≤ g.own := by
  obtain ⟨-, -, h3, -, -, h6, -⟩ := g.facts h
  exact mul_nonneg (by linarith) h3

theorem Group.waiting_nonneg {g : Group} (h : g.ok = true) : 0 ≤ g.waiting := by
  obtain ⟨-, -, -, h4, -, -, -, h8, -, h10, h11⟩ := g.facts h
  exact add_nonneg (mul_nonneg (g.own_nonneg h) h10)
    (mul_nonneg (mul_nonneg (by linarith) h4) h11)

/-- **From above.** `q t` is the probability that one channel is down on its own at time `t` after a
proof test, `c t` that of a failure of all together, and `p t` that the group is down. If `q` and
`c` stay within the model and `p t` is at most the probability of one of the two, then the average
of `p` is at most `g.upper`. -/
theorem Group.average_le {g : Group} (h : g.ok = true) {p q c : ℝ → ℝ}
    (hp : IntervalIntegrable p volume 0 g.interval)
    (hq0 : ∀ t ∈ Set.Icc (0 : ℝ) g.interval, 0 ≤ q t ∧ q t ≤ 1)
    (hq : ∀ t ∈ Set.Icc (0 : ℝ) g.interval, q t ≤ g.own * t + g.waiting)
    (hc : ∀ t ∈ Set.Icc (0 : ℝ) g.interval, c t ≤ g.beta * g.undetected * (t + g.repair) +
      g.betaDetected * g.detected * g.restore)
    (hpc : ∀ t ∈ Set.Icc (0 : ℝ) g.interval, p t ≤ tail g.channels g.fails (q t) + c t) :
    (∫ t in (0 : ℝ)..g.interval, p t) / g.interval ≤ g.upper := by
  obtain ⟨-, -, -, -, -, -, -, -, hT, -⟩ := g.facts h
  have hT' : (0 : ℝ) < g.interval := by exact_mod_cast hT
  set N := (g.channels.choose g.fails : ℝ)
  set K := (g.beta : ℝ) * g.undetected
  set D := (g.betaDetected : ℝ) * g.detected * g.restore
  have bound : ∫ t in (0 : ℝ)..g.interval, p t ≤ ∫ t in (0 : ℝ)..g.interval,
      (N * ((g.own : ℝ) * t + g.waiting) ^ g.fails + (K * t + (K * g.repair + D))) := by
    refine integral_mono_on hT'.le hp
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t ht => ?_
    obtain ⟨a, b⟩ := hq0 t ht
    have h1 := tail_le a b (g.fails_le h)
    have h2 : N * q t ^ g.fails ≤ N * ((g.own : ℝ) * t + g.waiting) ^ g.fails := by
      gcongr
      exact hq t ht
    have h3 := hc t ht
    have h4 := hpc t ht
    have e : K * (t + g.repair) + D = K * t + (K * g.repair + D) := by ring
    linarith
  rw [integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_affine_pow,
    integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const] at bound
  rw [div_le_iff₀ hT']
  refine le_trans bound (le_of_eq ?_)
  have e : (g.upper : ℝ) = N * (∑ k ∈ Finset.range (g.fails + 1),
      g.fails.choose k * ((g.own : ℝ) * g.interval) ^ k * (g.waiting : ℝ) ^ (g.fails - k) /
        (k + 1)) + (K * (g.interval / 2 + g.repair) + D) := by
    rw [Group.upper]
    push_cast [cast_averagePower, binom_eq_choose]
    rfl
  rw [e, smul_eq_mul]
  ring

/-- **From below.** Undetected failures alone give a channel a probability of being down of at
least `1 − exp (−a t)`, and the same for the failures of all together; repairs and detected
failures only add to it. With independent causes, the average of `p` is then at least `g.lower`. -/
theorem Group.le_average {g : Group} (h : g.ok = true) {p q c : ℝ → ℝ}
    (hp : IntervalIntegrable p volume 0 g.interval)
    (hq1 : ∀ t ∈ Set.Icc (0 : ℝ) g.interval, 1 - Real.exp (-(g.own * t)) ≤ q t)
    (hq : ∀ t ∈ Set.Icc (0 : ℝ) g.interval, q t ≤ g.own * t + g.waiting)
    (hq2 : ∀ t ∈ Set.Icc (0 : ℝ) g.interval, q t ≤ 1)
    (hc1 : ∀ t ∈ Set.Icc (0 : ℝ) g.interval,
      1 - Real.exp (-(g.beta * g.undetected * t)) ≤ c t)
    (hc : ∀ t ∈ Set.Icc (0 : ℝ) g.interval, c t ≤ g.beta * g.undetected * (t + g.repair) +
      g.betaDetected * g.detected * g.restore)
    (hc2 : ∀ t ∈ Set.Icc (0 : ℝ) g.interval, c t ≤ 1)
    (hpc : ∀ t ∈ Set.Icc (0 : ℝ) g.interval,
      tail g.channels g.fails (q t) * (1 - c t) + c t ≤ p t) :
    (g.lower : ℝ) ≤ (∫ t in (0 : ℝ)..g.interval, p t) / g.interval := by
  obtain ⟨-, -, h3, h4, h5, -, h7, -, hT, h10, h11⟩ := g.facts h
  have hT' : (0 : ℝ) < g.interval := by exact_mod_cast hT
  have hA : (0 : ℝ) ≤ g.own := by exact_mod_cast g.own_nonneg h
  have hB : (0 : ℝ) ≤ g.waiting := by exact_mod_cast g.waiting_nonneg h
  have hK : (0 : ℝ) ≤ g.beta * g.undetected := by exact_mod_cast mul_nonneg h5 h3
  have hr : (0 : ℝ) ≤ g.repair := by exact_mod_cast h10
  have hD : (0 : ℝ) ≤ g.betaDetected * g.detected * g.restore := by
    exact_mod_cast mul_nonneg (mul_nonneg h7 h4) h11
  set K := (g.beta : ℝ) * g.undetected with hKdef
  set N := (g.channels.choose g.fails : ℝ)
  set X := (g.own : ℝ) * g.interval with hXdef
  set Y := K * g.interval with hYdef
  set M := (g.commonMost : ℝ) with hM
  have hM' : M = K * (g.interval + g.repair) + g.betaDetected * g.detected * g.restore := by
    rw [hM, Group.commonMost, hKdef]
    push_cast
    ring
  -- the part due to each channel on its own, and the part due to the common failures
  set O : ℝ := if X + g.waiting ≤ 1 then
    N * (1 - (X + g.waiting)) ^ (g.channels - g.fails) else 0 with hO
  set R : ℝ := if M ≤ 1 then 1 - M else 0 with hR
  set s : ℝ := if Y ≤ 1 then 1 else 0 with hs
  have hR0 : 0 ≤ R := by rw [hR]; split_ifs <;> linarith
  have hO0 : 0 ≤ O := by
    rw [hO]
    split_ifs with hx
    · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
    · exact le_rfl
  set w : ℝ := (g.own : ℝ) * (1 - X / 2) with hw
  have bound : ∫ t in (0 : ℝ)..g.interval,
      (O * R * (w * t) ^ g.fails + s * (K * t - K ^ 2 / 2 * t ^ 2)) ≤
      ∫ t in (0 : ℝ)..g.interval, p t := by
    refine integral_mono_on hT'.le ((by fun_prop : Continuous _).intervalIntegrable _ _) hp
      fun t ht => ?_
    have t0 : 0 ≤ t := ht.1
    have tT : t ≤ g.interval := ht.2
    have q0 : 0 ≤ q t := by
      refine le_trans ?_ (hq1 t ht)
      have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hA t0))
      linarith
    have c0 : 0 ≤ c t := by
      refine le_trans ?_ (hc1 t ht)
      have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hK t0))
      linarith
    have tail0 : 0 ≤ tail g.channels g.fails (q t) :=
      le_trans (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg q0 _))
        (pow_nonneg (by linarith [hq2 t ht]) _)) (le_tail q0 (hq2 t ht) (g.fails_le h))
    have own : O * (w * t) ^ g.fails ≤ tail g.channels g.fails (q t) := by
      rw [hO]
      split_ifs with hx
      swap
      · simpa using tail0
      have hX1 : X ≤ 1 := by linarith
      have low : w * t ≤ q t := by
        have a := sub_sq_le_one_sub_exp (mul_nonneg hA t0)
        have atX : (g.own : ℝ) * t ≤ X := by rw [hXdef]; gcongr
        have step : w * t ≤ g.own * t - (g.own * t) ^ 2 / 2 := by
          rw [hw]
          nlinarith [mul_nonneg (mul_nonneg hA t0) (sub_nonneg.mpr atX)]
        linarith [hq1 t ht]
      have low0 : 0 ≤ w * t := by
        rw [hw]
        exact mul_nonneg (mul_nonneg hA (by linarith)) t0
      have high : q t ≤ X + g.waiting := by
        refine le_trans (hq t ht) ?_
        rw [hXdef]
        gcongr
      refine le_trans ?_ (le_tail q0 (hq2 t ht) (g.fails_le h))
      have rest : (1 - (X + g.waiting)) ^ (g.channels - g.fails) ≤
          (1 - q t) ^ (g.channels - g.fails) :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
      calc N * (1 - (X + g.waiting)) ^ (g.channels - g.fails) * (w * t) ^ g.fails
          = N * (w * t) ^ g.fails * (1 - (X + g.waiting)) ^ (g.channels - g.fails) := by ring
        _ ≤ N * q t ^ g.fails * (1 - q t) ^ (g.channels - g.fails) := by
          gcongr
    have rest : R ≤ 1 - c t := by
      rw [hR]
      split_ifs
      · have : c t ≤ M := by
          refine le_trans (hc t ht) ?_
          rw [hM']
          gcongr
        linarith
      · linarith [hc2 t ht]
    have common : s * (K * t - K ^ 2 / 2 * t ^ 2) ≤ c t := by
      rw [hs]
      split_ifs
      · have a := sub_sq_le_one_sub_exp (mul_nonneg hK t0)
        have b := hc1 t ht
        nlinarith
      · simpa using c0
    have prod : O * R * (w * t) ^ g.fails ≤ tail g.channels g.fails (q t) * (1 - c t) := by
      have pos : 0 ≤ O * (w * t) ^ g.fails := by
        rw [hO]
        split_ifs with hx
        · refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _))
            (pow_nonneg ?_ _)
          rw [hw]
          exact mul_nonneg (mul_nonneg hA (by linarith)) t0
        · simp
      calc O * R * (w * t) ^ g.fails = O * (w * t) ^ g.fails * R := by ring
        _ ≤ tail g.channels g.fails (q t) * (1 - c t) := mul_le_mul own rest hR0 tail0
    linarith [hpc t ht]
  have e1 : ∫ t in (0 : ℝ)..g.interval, (w * t) ^ g.fails =
      g.interval * (w * g.interval) ^ g.fails / (g.fails + 1) := by
    simp_rw [mul_pow]
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
      sub_zero, pow_succ]
    ring
  rw [integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, e1,
    integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
    integral_pow] at bound
  rw [le_div_iff₀ hT']
  refine le_trans (le_of_eq ?_) bound
  have eO : (g.lowerOwn : ℝ) = O * (w * g.interval) ^ g.fails / (g.fails + 1) := by
    have ew : w * g.interval = X * (1 - X / 2) := by rw [hw, hXdef]; ring
    have cond : (g.own * g.interval + g.waiting ≤ 1) ↔ X + (g.waiting : ℝ) ≤ 1 := by
      rw [hXdef]; exact_mod_cast Iff.rfl
    rw [ew, hO, Group.lowerOwn]
    dsimp only
    by_cases hx : g.own * g.interval + g.waiting ≤ 1
    · rw [ite_eq_left hx, ite_eq_left (cond.mp hx), hXdef]
      push_cast [binom_eq_choose]
      rfl
    · rw [ite_eq_right hx, ite_eq_right fun k => hx (cond.mpr k)]
      simp
  have eR : ((if g.commonMost ≤ 1 then 1 - g.commonMost else 0 : ℚ) : ℝ) = R := by
    have cond : g.commonMost ≤ 1 ↔ M ≤ 1 := by rw [hM]; exact_mod_cast Iff.rfl
    rw [hR]
    by_cases hx : g.commonMost ≤ 1
    · rw [ite_eq_left hx, ite_eq_left (cond.mp hx), hM]; push_cast; rfl
    · rw [ite_eq_right hx, ite_eq_right fun k => hx (cond.mpr k)]; simp
  have eC : (g.lowerCommon : ℝ) = s * (Y / 2 - Y ^ 2 / 6) := by
    have eY : ((g.beta * g.undetected * g.interval : ℚ) : ℝ) = Y := by
      rw [hYdef, hKdef]; push_cast; ring
    have cond : g.beta * g.undetected * g.interval ≤ 1 ↔ Y ≤ 1 := by
      rw [← eY]; exact_mod_cast Iff.rfl
    rw [hs, Group.lowerCommon]
    dsimp only
    by_cases hx : g.beta * g.undetected * g.interval ≤ 1
    · rw [ite_eq_left hx, ite_eq_left (cond.mp hx), ← eY]; push_cast; ring
    · rw [ite_eq_right hx, ite_eq_right fun k => hx (cond.mpr k)]; simp
  rw [Group.lower, Rat.cast_add, Rat.cast_mul, eO, eR, eC, hYdef]
  push_cast
  ring

end Englib.ProofTest
