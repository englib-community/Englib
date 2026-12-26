/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.GraphFloat
public import Englib.Core.NeuralNet.SoftmaxError.Defs

/-!
# The error of a softmax as run in floating point

`Englib.Core.NeuralNet.GraphFloat` bounds the outputs of a softmax as run from the ranges of its
inputs. This module bounds how far each output is from the **exact softmax of the inputs as
computed**, which is what a proof needs to carry a claim back through the softmax. The softmax is
the one of `NeuralNet.SoftF`: the largest input `m` subtracted from each input, rounded; the
exponential of a library of declared accuracy; the sum in any order; the quotients, rounded.

With `p_j = e^(x_j − m)`, at most 1, and `T = Σ_j p_j`, at least 1: each computed exponential is
within `ρ p_j + c η` of `p_j` (`relErr`), their computed sum within `σ T` of `T` (`sumErr`), and
each quotient within `(ρ + c η + σ) / (1 − σ)` of `p_j / T` (`quotErr`). The bound does not depend
on how wide the ranges of the inputs are, except through the rounding of `x_j − m`.

## Main statements

* `SoftmaxError.softF_err`: **every output of a softmax as run is within `total` of the exact
  softmax of its inputs**, if the library meets its declared accuracy.

## Tags

softmax, floating point, rounding error, attention

## Summary

- Contents: the rounding error of a softmax, from the declared accuracy of the exponential
- Results: **each output as run is within the bound of the exact softmax of the same inputs**
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace SoftmaxError

open _root_.Englib.Float (Fmt Rounds TSum le_upQ pow_le_inv)

/-- One exponential of a softmax as run, `x` the input less the largest one. -/
lemma exp_err {F : Fmt} {c W x z t : ℚ} (hc : 0 ≤ c) (hu : 0 ≤ F.u) (hW : W ≤ F.max)
    (hmax : expUp (F.u * W + F.eta) ≤ F.max) (h0 : x ≤ 0) (hx : |x| ≤ W)
    (hz : Rounds F x z) (ht : LibExp F c z t) :
    0 ≤ t ∧ |(t : ℝ) - Real.exp x| ≤ relErr F c W * Real.exp x + c * F.eta := by
  set D := F.u * W + F.eta with hD
  have d1 : |z - x| ≤ D := (hz (hx.trans hW)).trans (by
    have := mul_le_mul_of_nonneg_left hx hu; linarith)
  have d2 : |(z : ℝ) - x| ≤ (D : ℝ) := by exact_mod_cast d1
  have hg := le_expUp D
  have hp := Real.exp_pos (x : ℝ)
  have ez : Real.exp z = Real.exp x * Real.exp (z - x) := by rw [← Real.exp_add]; ring_nf
  have e1 : Real.exp ((z : ℝ) - x) ≤ (expUp D : ℝ) :=
    (Real.exp_le_exp.2 ((le_abs_self _).trans d2)).trans hg
  have e2 : |Real.exp ((z : ℝ) - x) - 1| ≤ expUp D - 1 := by
    rw [abs_le]
    constructor
    · -- `2 ≤ e^a + e^(−a)`
      have h1 := Real.add_one_le_exp ((z : ℝ) - x)
      have h2 := Real.add_one_le_exp (D : ℝ)
      linarith [(abs_le.1 d2).1]
    · linarith
  have hx0 : (x : ℝ) ≤ 0 := by exact_mod_cast h0
  have hle : Real.exp z ≤ F.max := by
    rw [ez]
    have : Real.exp (x : ℝ) ≤ 1 := Real.exp_le_one_iff.2 hx0
    have h3 := mul_le_mul this e1 (Real.exp_pos _).le zero_le_one
    have h4 : (expUp D : ℝ) ≤ F.max := by exact_mod_cast hmax
    linarith
  obtain ⟨t0, t1⟩ := ht hle
  refine ⟨t0, ?_⟩
  have a1 : |Real.exp z - Real.exp x| ≤ Real.exp x * (expUp D - 1) := by
    rw [ez, show Real.exp (x : ℝ) * Real.exp (z - x) - Real.exp x =
      Real.exp x * (Real.exp (z - x) - 1) by ring, abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left e2 hp.le
  have a2 : Real.exp z ≤ Real.exp x * expUp D := by
    rw [ez]; exact mul_le_mul_of_nonneg_left e1 hp.le
  have hcu : (0 : ℝ) ≤ c * F.u := by exact_mod_cast mul_nonneg hc hu
  have a3 := mul_le_mul_of_nonneg_left a2 hcu
  have tri := abs_add_le ((t : ℝ) - Real.exp z) (Real.exp z - Real.exp x)
  rw [sub_add_sub_cancel] at tri
  unfold relErr
  dsimp only
  rw [← hD]
  push_cast
  linarith

/-- The errors of the terms of a sum add up. -/
lemma sum_err {p : ℚ → ℝ} {ρ κ : ℝ} : ∀ {x e : List ℚ},
    List.Forall₂ (fun a t : ℚ => |(t : ℝ) - p a| ≤ ρ * p a + κ) x e →
      |((e.sum : ℚ) : ℝ) - (x.map p).sum| ≤ ρ * (x.map p).sum + x.length * κ
  | _, _, .nil => by simp
  | a :: x, t :: e, .cons h hs => by
    have ih := sum_err hs
    have tri := abs_add_le ((t : ℝ) - p a) (((e.sum : ℚ) : ℝ) - (x.map p).sum)
    simp only [List.sum_cons, List.map_cons, List.length_cons, Rat.cast_add, Nat.cast_add,
      Nat.cast_one]
    rw [show (t : ℝ) + e.sum - (p a + (x.map p).sum) =
      (t : ℝ) - p a + ((e.sum : ℚ) - (x.map p).sum) by ring]
    linarith

/-- The exponentials of a softmax as run, one by one. -/
lemma terms_err {F : Fmt} {c W m : ℚ} (hc : 0 ≤ c) (hu : 0 ≤ F.u)
    (hW : W ≤ F.max) (hmax : expUp (F.u * W + F.eta) ≤ F.max) : ∀ {x z e : List ℚ},
    (∀ a ∈ x, a ≤ m ∧ |a - m| ≤ W) → List.Forall₂ (ShiftF F true m) x z →
      List.Forall₂ (LibExp F c) z e →
        List.Forall₂ (fun a t : ℚ => |(t : ℝ) - Real.exp ((a : ℝ) - m)| ≤
          (relErr F c W : ℝ) * Real.exp ((a : ℝ) - m) + ((c * F.eta : ℚ) : ℝ)) x e ∧
          ∀ t ∈ e, 0 ≤ t
  | [], _, _, _, .nil, .nil => ⟨.nil, by simp⟩
  | a :: x, _ :: _, _ :: _, h, .cons hz hzs, .cons ht hts => by
    obtain ⟨i1, i2⟩ := terms_err hc hu hW hmax
      (fun b hb => h b (List.mem_cons_of_mem _ hb)) hzs hts
    obtain ⟨h1, h2⟩ := h a List.mem_cons_self
    simp only [ShiftF, ite_true] at hz
    obtain ⟨j1, j2⟩ := exp_err hc hu hW hmax (sub_nonpos.2 h1) h2 hz ht
    refine ⟨.cons (by push_cast at j2 ⊢; exact j2) i1, fun t ht' => ?_⟩
    rcases List.mem_cons.1 ht' with rfl | ht'
    · exact j1
    · exact i2 t ht'

/-- The quotient of an exponential by the sum, before its rounding. -/
lemma quot_err {ρ κ σ p T e S : ℝ} (hρ : 0 ≤ ρ) (hκ : 0 ≤ κ) (hσ : 0 ≤ σ) (hσ1 : σ < 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hT : 1 ≤ T) (he : |e - p| ≤ ρ * p + κ) (hS : |S - T| ≤ σ * T) :
    |e / S - p / T| ≤ (ρ + κ + σ) / (1 - σ) := by
  have h1 : 0 < 1 - σ := by linarith
  have hT0 : 0 < T := by linarith
  have hS1 : T * (1 - σ) ≤ S := by linarith [(abs_le.1 hS).1]
  have hS0 : 0 < S := lt_of_lt_of_le (mul_pos hT0 h1) hS1
  have hS2 : 1 - σ ≤ S := le_trans (by nlinarith) hS1
  have key : e / S - p / T = ((e - p) * T + p * (T - S)) / (S * T) := by
    field_simp; ring
  rw [key, abs_div, abs_of_pos (mul_pos hS0 hT0), div_le_div_iff₀ (mul_pos hS0 hT0) h1]
  have b1 : |(e - p) * T + p * (T - S)| ≤ (ρ + κ + σ) * T := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hT0, abs_of_nonneg hp0, abs_sub_comm T S]
    have c1 := mul_le_mul_of_nonneg_right he hT0.le
    have c2 := mul_le_mul hp1 hS (abs_nonneg _) zero_le_one
    have c3 : ρ * p * T ≤ ρ * 1 * T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1 hρ) hT0.le
    nlinarith
  have hsum : 0 ≤ ρ + κ + σ := by linarith
  calc |(e - p) * T + p * (T - S)| * (1 - σ) ≤ (ρ + κ + σ) * T * (1 - σ) :=
        mul_le_mul_of_nonneg_right b1 h1.le
    _ ≤ (ρ + κ + σ) * T * S := mul_le_mul_of_nonneg_left hS2 (mul_nonneg hsum hT0.le)
    _ = (ρ + κ + σ) * (S * T) := by ring

lemma one_le_expUp {q : ℚ} (h : 0 ≤ q) : 1 ≤ expUp q := by
  have h1 := le_expUp q
  have h2 := Real.add_one_le_exp (q : ℝ)
  have h3 : (0 : ℝ) ≤ q := by exact_mod_cast h
  have : (1 : ℝ) ≤ expUp q := by linarith
  exact_mod_cast this

/-- **The error of a softmax as run**: every output is within `total P c W n` of the exact softmax
of its `n` inputs, if `ok`, the inputs being within `W` of each other. -/
theorem softF_err {P : Prec} {c W : ℚ} {x y : List ℚ} (hok : ok P c W x.length = true)
    (hW : ∀ a ∈ x, ∀ b ∈ x, |a - b| ≤ W) (hy : SoftF P true c x y) (j : ℕ) (hj : j < x.length) :
    |((y.getD j 0 : ℚ) : ℝ) - Real.exp (x.getD j 0 : ℚ) /
      (x.map fun a : ℚ => Real.exp a).sum| ≤ (total P c W x.length : ℚ) := by
  obtain ⟨m, z, e, S, hm, hz, he, hS, hq⟩ := hy
  obtain ⟨hmx, hmax⟩ := hm rfl
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hc, hu⟩, heta⟩, hWm⟩, hUp⟩, hku⟩, hguard⟩, hσ1⟩, hadd⟩ := hok
  set F := P.acc with hF
  set n := x.length with hn
  set k := n - 1 with hk
  obtain ⟨hT, he0⟩ := terms_err (m := m) hc hu hWm hUp
    (fun a ha => ⟨hmax a ha, hW a ha m hmx⟩) hz he
  set ρ := relErr F c W with hρdef
  set κ := c * F.eta with hκdef
  set σ := sumErr F c W n with hσdef
  have hκ : 0 ≤ κ := mul_nonneg hc heta
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW m hmx m hmx)
  have hD0 : 0 ≤ F.u * W + F.eta := by positivity
  have hg := one_le_expUp hD0
  have hρ : 0 ≤ ρ := by
    rw [hρdef]; unfold relErr; dsimp only
    have : 0 ≤ c * F.u * expUp (F.u * W + F.eta) := by positivity
    linarith
  -- the exact terms and their sum
  let p : ℚ → ℝ := fun a => Real.exp ((a : ℝ) - m)
  have hp1 : ∀ a ∈ x, p a ≤ 1 := fun a ha =>
    Real.exp_le_one_iff.2 (sub_nonpos.2 (by exact_mod_cast hmax a ha))
  set T := (x.map p).sum with hTdef
  have hT1 : 1 ≤ T := by
    have h1 : p m = 1 := by simp [p]
    rw [hTdef, ← h1]
    refine List.single_le_sum (fun t ht => ?_) _ (List.mem_map_of_mem hmx)
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 ht
    exact (Real.exp_pos _).le
  have hlen : e.length = n := by rw [← he.length_eq, ← hz.length_eq]
  have s1 := sum_err hT
  rw [← hTdef] at s1
  have hTn : T ≤ n := by
    have : ∀ l : List ℚ, (∀ a ∈ l, p a ≤ 1) → (l.map p).sum ≤ l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        intro h
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        push_cast
        linarith [h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
    exact this x hp1
  have habs := sum_abs_of_nonneg he0
  have hs0 : 0 ≤ e.sum := habs ▸ List.sum_nonneg (by simp)
  have hn0 : (0 : ℚ) ≤ n := Nat.cast_nonneg _
  have hk0 : (0 : ℚ) ≤ k := Nat.cast_nonneg _
  have hpow : (1 + F.u) ^ k ≤ softPn F k := (pow_le_inv hu hku).trans (le_upQ _)
  have hpow1 : 1 ≤ (1 + F.u) ^ k := one_le_pow₀ (by linarith)
  -- the sum as run
  have hρR : (0 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hκR : (0 : ℝ) ≤ κ := by exact_mod_cast hκ
  have s2 : e.sum ≤ n * (1 + (ρ + κ)) := by
    have h1 := (abs_le.1 s1).2
    have h2 := mul_le_mul_of_nonneg_left hTn hρR
    have : ((e.sum : ℚ) : ℝ) ≤ ((n * (1 + (ρ + κ)) : ℚ) : ℝ) := by push_cast at h1 ⊢; linarith
    exact_mod_cast this
  have guard : (1 + F.u) ^ (e.length - 1) * ((e.map abs).sum + (e.length - 1 : ℕ) * F.eta) ≤
      F.max := by
    rw [hlen, habs]
    have hke : 0 ≤ (k : ℚ) * F.eta := mul_nonneg hk0 heta
    exact le_trans (mul_le_mul hpow (by linarith) (by linarith) (by linarith)) hguard
  have err := hS.err hu heta guard
  rw [hlen, habs] at err
  set a := ρ + n * κ with ha
  have ha0 : 0 ≤ a := add_nonneg hρ (mul_nonneg hn0 hκ)
  have haR : ((a : ℚ) : ℝ) = ρ + n * κ := by rw [ha]; push_cast; ring
  have hnκ : (0 : ℝ) ≤ (n : ℝ) * κ := mul_nonneg (Nat.cast_nonneg _) hκR
  have s3 : |((e.sum : ℚ) : ℝ) - T| ≤ a * T := by
    refine s1.trans ?_
    rw [haR]
    nlinarith
  have hP0 : 0 ≤ softPn F k - 1 := by linarith
  have hES : 0 ≤ softES F k (1 + a) := by
    unfold softES
    have : 0 ≤ softPn F k := by linarith
    positivity
  have hσe : σ = a + softES F k (1 + a) := by
    rw [hσdef, sumErr]
  have hσ0 : 0 ≤ σ := by rw [hσe]; linarith
  have s4 : |(S : ℝ) - T| ≤ σ * T := by
    have h1 : |((S - e.sum : ℚ) : ℝ)| ≤ (softES F k (1 + a) : ℚ) * T := by
      have h2 : |S - e.sum| ≤ (softPn F k - 1) * e.sum + k * softPn F k * F.eta := by
        refine err.trans ?_
        have e1 := mul_le_mul_of_nonneg_right (sub_le_sub_right hpow 1) hs0
        have e2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hk0) heta
        linarith
      have h3 : ((e.sum : ℚ) : ℝ) ≤ (1 + a) * T := by linarith [(abs_le.1 s3).2]
      have h4 : (0 : ℝ) ≤ (softPn F k - 1 : ℚ) := by exact_mod_cast hP0
      have h5 := mul_le_mul_of_nonneg_left h3 h4
      have h6 : (0 : ℝ) ≤ (k * softPn F k * F.eta : ℚ) := by
        have : 0 ≤ softPn F k := by linarith
        exact_mod_cast (by positivity : 0 ≤ (k : ℚ) * softPn F k * F.eta)
      have h7 : |((S - e.sum : ℚ) : ℝ)| ≤
          (((softPn F k - 1) * e.sum + k * softPn F k * F.eta : ℚ) : ℝ) := by exact_mod_cast h2
      refine h7.trans ?_
      unfold softES
      push_cast at h5 h6 ⊢
      nlinarith
    have tri := abs_add_le ((S : ℝ) - e.sum) ((e.sum : ℚ) - T)
    rw [sub_add_sub_cancel] at tri
    rw [Rat.cast_sub] at h1
    rw [hσe, Rat.cast_add]
    linarith
  -- each quotient
  obtain ⟨l1, g1⟩ := GraphProof.forall₂_getD hT
  obtain ⟨l2, g2⟩ := GraphProof.forall₂_getD hq
  have g1j := g1 j hj
  have hje : j < e.length := by rw [hlen]; exact hj
  have g2j := g2 j hje
  have ee : e[j] = e.getD j 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hje]; rfl
  have ex : x[j] = x.getD j 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  rw [ee] at g2j
  rw [ex] at g1j
  have hσR : (0 : ℝ) ≤ σ := by exact_mod_cast hσ0
  have hσ1R : (σ : ℝ) < 1 := by exact_mod_cast hσ1
  have hmem : x.getD j 0 ∈ x := ex ▸ List.getElem_mem hj
  have q1 := quot_err hρR hκR hσR hσ1R (Real.exp_pos _).le (hp1 _ hmem) hT1 g1j s4
  have hQ : ((ρ : ℝ) + κ + σ) / (1 - σ) = (quotErr F c W n : ℚ) := by
    rw [show quotErr F c W n = (ρ + κ + σ) / (1 - σ) from rfl]; push_cast; ring
  rw [hQ] at q1
  have hs1 : |p (x.getD j 0) / T| ≤ 1 := by
    have hT0 : 0 < T := by linarith
    rw [abs_of_nonneg (div_nonneg (Real.exp_pos _).le hT0.le), div_le_one hT0]
    exact (hp1 _ hmem).trans hT1
  have q2 : |e.getD j 0 / S| ≤ 1 + quotErr F c W n := by
    have h1 := abs_sub_abs_le_abs_sub (((e.getD j 0 : ℚ) : ℝ) / S) (p (x.getD j 0) / T)
    have : |((e.getD j 0 / S : ℚ) : ℝ)| ≤ ((1 + quotErr F c W n : ℚ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  have q3 := addF_err q2 hadd g2j
  have q3' : |((y.getD j 0 : ℚ) : ℝ) - ((e.getD j 0 / S : ℚ) : ℝ)| ≤
      (addErr P (1 + quotErr F c W n) : ℚ) := by exact_mod_cast q3
  -- the exact softmax does not see the shift
  have shift : p (x.getD j 0) / T =
      Real.exp (x.getD j 0 : ℚ) / (x.map fun a : ℚ => Real.exp a).sum := by
    have h1 : T = (x.map fun a : ℚ => Real.exp a).sum * Real.exp (-(m : ℝ)) := by
      rw [hTdef, ← List.sum_map_mul_right]
      refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
      simp only [p]; rw [← Real.exp_add]; ring_nf
    have h2 : p (x.getD j 0) = Real.exp (x.getD j 0 : ℚ) * Real.exp (-(m : ℝ)) := by
      simp only [p]; rw [← Real.exp_add]; ring_nf
    rw [h1, h2, mul_div_mul_right _ _ (Real.exp_pos _).ne']
  rw [← shift]
  have tri := abs_add_le (((y.getD j 0 : ℚ) : ℝ) - ((e.getD j 0 / S : ℚ) : ℝ))
    (((e.getD j 0 / S : ℚ) : ℝ) - p (x.getD j 0) / T)
  rw [sub_add_sub_cancel] at tri
  unfold total
  push_cast at q1 q3' tri ⊢
  linarith

/-- Two entries of a vector of a box are within `width` of each other. -/
lemma abs_sub_le_width {l u x : List ℚ} (h : InBox l u x) :
    ∀ a ∈ x, ∀ b ∈ x, |a - b| ≤ width l u := by
  have up : ∀ a ∈ x, a ≤ lmax u := fun a ha => by
    obtain ⟨b, hb, hab⟩ := inBox_mem_le h a ha
    exact hab.trans (le_lmax hb)
  have key : ∀ {l u x : List ℚ}, InBox l u x → ∀ a ∈ x, ∃ b ∈ l, b ≤ a := by
    intro l
    induction l with
    | nil => intro u x h a ha; rcases u with _ | _ <;> rcases x with _ | _ <;> simp_all [InBox]
    | cons b l ih =>
      intro u x h a ha
      rcases u with _ | ⟨c, u⟩ <;> rcases x with _ | ⟨d, x⟩ <;> simp only [InBox] at h
      rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨b, List.mem_cons_self, h.1⟩
      · obtain ⟨b', hb', hab⟩ := ih h.2.2 a ha
        exact ⟨b', List.mem_cons_of_mem _ hb', hab⟩
  have dn : ∀ a ∈ x, -a ≤ lmax (l.map (- ·)) := fun a ha => by
    obtain ⟨b, hb, hab⟩ := key h a ha
    exact (neg_le_neg hab).trans (le_lmax (List.mem_map_of_mem hb))
  intro a ha b hb
  unfold width
  exact abs_le.2 ⟨by linarith [up b hb, dn a ha], by linarith [up a ha, dn b hb]⟩

open GraphProof in
/-- **The error of a softmax as run, over a box**: every output is within `total` of the exact
softmax of its inputs, over the real numbers. -/
theorem soft_err {P : Prec} {c : ℚ} {l u x y : Array ℚ} (hx : BoxQ l u x)
    (hok : ok P c (width l.toList u.toList) x.size = true)
    (hy : SoftF P true c x.toList y.toList) {j : ℕ} (hj : j < x.size) :
    |at0 (castA y) j - at0 (softR (castA x)) j| ≤
      (total P c (width l.toList u.toList) x.size : ℚ) := by
  have h := softF_err (x := x.toList) (by simpa using hok) (abs_sub_le_width hx) hy j
    (by simpa using hj)
  rw [at0_toList, at0_toList] at h
  have e : (x.toList.map fun a : ℚ => Real.exp a).sum =
      ∑ k ∈ Finset.range x.size, Real.exp (at0 (castA x) k) := by
    have key : ∀ l : List ℚ, (l.map fun a : ℚ => Real.exp a).sum =
        ∑ k ∈ Finset.range l.length, Real.exp ((l.getD k 0 : ℚ) : ℝ) := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']
        simp [add_comm]
    rw [key, Array.length_toList]
    exact Finset.sum_congr rfl fun k _ => by rw [at0_castA, at0_toList]
  rw [at0_castA]
  simp only [softR, castA_size, at0_rangeMap, ite_eq_left hj]
  rw [← e, at0_castA]
  simpa using h

end SoftmaxError

end NeuralNet

end Englib
