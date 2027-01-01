/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Dynamics.Barrier.Defs
public import Englib.Core.Dynamics.Lyapunov.SOS
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Barrier certificates: sets of states that are never reached

For a polynomial system `ẋ = f(x)` (or `x[k+1] = f(x[k])`), a polynomial `B` with `B ≤ 0` where
the motion may start, `B > 0` where it must never be, and `dB/dt ≤ λ B` (or `B(f(x)) ≤ λ B(x)`)
everywhere shows that no motion goes from the first to the second (`Cert.safe`,
`Cert.safe_step`). The three signs are sums of squares, so a certificate is checked with exact
fractions.

The idea is the barrier certificate of S. Prajna and A. Jadbabaie, *Safety verification of hybrid
systems using barrier certificates* (2004), with the rate `λ` of H. Kong et al.,
*Exponential-condition-based barrier certificate generation* (2013).

What it does not cover: that the polynomial system describes the real one; disturbances and
inputs; the values between two steps in discrete time. The decrease condition holds everywhere,
so a system that is safe only because of what it does inside some region may have no certificate
here.

## Field

490105 (Dynamical systems in applications).

## Summary

- Contents: barrier certificates for polynomial systems `ẋ = f(x)` and `x[k+1] = f(x[k])`, by
  sums of squares
- Results: **no motion that starts in an initial set ever enters an unsafe set**
-/

@[expose] public section

namespace Englib.Barrier

open Englib.MvPoly

/-- The point `x` is in the set: every polynomial of the set is nonnegative there. -/
def Region.Mem (R : Region) (x : ℕ → ℝ) : Prop := ∀ p ∈ R.parts, 0 ≤ ev p.1 x

lemma Form.ev_nonneg {s : Form} (h : s.nonneg = true) (x : ℕ → ℝ) : 0 ≤ ev s.poly x := by
  have hD : ∀ i, 0 ≤ s.D i := fun i =>
    of_decide_eq_true (List.all_eq_true.1 h i (List.mem_finRange i))
  rw [Form.poly, MatQ.ldl_eq, gramQ_eq]
  exact SOSLyapunovCert.ev_gram_nonneg _ _ _ hD x

lemma Region.weighted_nonneg {R : Region} (h : R.nonneg = true) {x : ℕ → ℝ} (hx : R.Mem x) :
    0 ≤ ev R.weighted x := by
  simp only [Region.nonneg, Bool.and_eq_true] at h
  rw [Region.weighted, ev_flatMap]
  refine List.sum_nonneg fun v hv => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
  rw [ev_mul]
  exact mul_nonneg (Form.ev_nonneg (List.all_eq_true.1 h.2 p hp) x) (hx p hp)

/-- What `Cert.ok` says, condition by condition. -/
structure Cert.Valid {n : ℕ} (c : Cert) (discrete : Bool) (f : Fin n → MvPoly) : Prop where
  eps_pos : 0 < c.eps
  lambda_nonneg : discrete = true → 0 ≤ c.lambda
  initial : ∀ R ∈ c.initial, R.nonneg = true ∧ eqv (c.initialPoly R) R.gram.poly = true
  unsafeSet : ∀ R ∈ c.unsafeSets, R.nonneg = true ∧ eqv (c.unsafePoly R) R.gram.poly = true
  decrease : c.decrease.nonneg = true ∧ eqv (c.decreasePoly discrete f) c.decrease.poly = true

lemma Cert.valid_of_ok {n : ℕ} {c : Cert} {discrete : Bool} {f : Fin n → MvPoly}
    (h : c.ok discrete f = true) : c.Valid discrete f := by
  simp only [Cert.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨he, hl⟩, hi⟩, hu⟩, hd⟩, hq⟩ := h
  refine ⟨he, fun hdis => ?_, hi, hu, hd, hq⟩
  subst hdis
  simpa using hl

variable {n : ℕ} {c : Cert} {discrete : Bool} {f : Fin n → MvPoly}

/-- `B ≤ 0` on every set the motion may start in. -/
theorem Cert.Valid.initial_le (h : c.Valid discrete f) {R : Region} (hR : R ∈ c.initial)
    {x : ℕ → ℝ} (hx : R.Mem x) : ev c.B x ≤ 0 := by
  obtain ⟨hn, he⟩ := h.initial R hR
  have hg := Form.ev_nonneg (s := R.gram) (by
    simp only [Region.nonneg, Bool.and_eq_true] at hn; exact hn.1) x
  rw [← ev_eq_of_eqv he, Cert.initialPoly, ev_smul, ev_add] at hg
  have := Region.weighted_nonneg hn hx
  push_cast at hg
  linarith

/-- `B ≥ ε` on every set the motion must never enter. -/
theorem Cert.Valid.unsafe_ge (h : c.Valid discrete f) {R : Region} (hR : R ∈ c.unsafeSets)
    {x : ℕ → ℝ} (hx : R.Mem x) : (c.eps : ℝ) ≤ ev c.B x := by
  obtain ⟨hn, he⟩ := h.unsafeSet R hR
  have hg := Form.ev_nonneg (s := R.gram) (by
    simp only [Region.nonneg, Bool.and_eq_true] at hn; exact hn.1) x
  rw [← ev_eq_of_eqv he, Cert.unsafePoly, ev_add, ev_add, ev_smul] at hg
  have := Region.weighted_nonneg hn hx
  have hc : ev (const (-c.eps)) x = -(c.eps : ℝ) := by simp [const, ev, mono]
  rw [hc] at hg
  push_cast at hg
  linarith

/-- The decrease condition at a point. -/
theorem Cert.Valid.decrease_nonneg (h : c.Valid discrete f) (x : ℕ → ℝ) :
    0 ≤ ev (c.decreasePoly discrete f) x := by
  rw [ev_eq_of_eqv h.decrease.2]
  exact Form.ev_nonneg h.decrease.1 x

/-- **Safety in continuous time**: a motion of `ẋ = f(x)` on `[0, T]` that starts in an initial
set is in no unsafe set at any time of `[0, T]`. -/
theorem Cert.Valid.safe (h : c.Valid false f) {x : ℝ → Fin n → ℝ} {T : ℝ}
    (hx : ∀ t ∈ Set.Icc 0 T, HasDerivAt x (fun j => ev (f j) (env (x t))) t)
    {I : Region} (hI : I ∈ c.initial) (h0 : I.Mem (env (x 0)))
    {U : Region} (hU : U ∈ c.unsafeSets) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ¬ U.Mem (env (x t)) := by
  intro hmem
  set a : ℝ := (c.lambda : ℝ)
  set g : ℝ → ℝ := fun s => Real.exp (-a * s) * ev c.B (env (x s)) with hg
  have hder : ∀ s ∈ Set.Icc 0 T, HasDerivAt g
      (Real.exp (-a * s) * (-a) * ev c.B (env (x s)) +
        Real.exp (-a * s) * ev (lie c.B f) (env (x s))) s := by
    intro s hs
    have h1 : HasDerivAt (fun s => Real.exp (-a * s)) (Real.exp (-a * s) * (-a)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-a)).exp
    exact h1.mul (hasDerivAt_lie c.B f (hx s hs))
  have hanti : AntitoneOn g (Set.Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hder s (interior_subset hs)).hasDerivWithinAt) fun s _ => ?_
    have hq := h.decrease_nonneg (env (x s))
    simp only [Cert.decreasePoly, Bool.false_eq_true, ↓reduceIte, ev_add, ev_smul] at hq
    push_cast at hq
    have := mul_nonneg (Real.exp_pos (-a * s)).le hq
    change 0 ≤ Real.exp (-a * s) * (a * _ + -1 * _) at this
    nlinarith
  have hle := hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  have h00 : g 0 ≤ 0 := by
    simp only [hg, mul_zero, Real.exp_zero, one_mul]
    exact h.initial_le hI h0
  have hpos : 0 < g t := mul_pos (Real.exp_pos _)
    (lt_of_lt_of_le (by exact_mod_cast h.eps_pos) (h.unsafe_ge hU hmem))
  linarith

/-- **Safety in discrete time**: a motion of `x[k+1] = f(x[k])` that starts in an initial set is
in no unsafe set at any step. -/
theorem Cert.Valid.safe_step (h : c.Valid true f) {x : ℕ → Fin n → ℝ}
    (hx : ∀ k, x (k + 1) = fun j => ev (f j) (env (x k)))
    {I : Region} (hI : I ∈ c.initial) (h0 : I.Mem (env (x 0)))
    {U : Region} (hU : U ∈ c.unsafeSets) (k : ℕ) : ¬ U.Mem (env (x k)) := by
  intro hmem
  have hle : ∀ k, ev c.B (env (x k)) ≤ 0 := by
    intro k
    induction k with
    | zero => exact h.initial_le hI h0
    | succ k ih =>
      have hq := h.decrease_nonneg (env (x k))
      simp only [Cert.decreasePoly, ↓reduceIte, ev_add, ev_smul, ev_comp] at hq
      have he : (fun i => ev (fext f i) (env (x k))) = env (x (k + 1)) := by
        funext i
        rw [hx k]
        unfold fext env
        split
        · rfl
        · simp [ev]
      rw [he] at hq
      push_cast at hq
      have hl : (0 : ℝ) ≤ c.lambda := by exact_mod_cast h.lambda_nonneg rfl
      have := mul_nonpos_of_nonneg_of_nonpos hl ih
      linarith
  have := h.unsafe_ge hU hmem
  have : (0 : ℝ) < c.eps := by exact_mod_cast h.eps_pos
  linarith [hle k]

end Englib.Barrier
