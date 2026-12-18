/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Control.InvariantEllipsoid.DwellTime.Defs
public import Englib.Control.InvariantEllipsoid
public import Englib.Core.Dynamics.Lyapunov.DwellTime

/-!
# Dwell time with disturbances: a bound on the state

A closed loop that switches among modes, `x[k+1] = A_{s(k)} x[k] + B_{s(k)} w[k]`, with a
disturbance `|w[k]|² ≤ μ` at every step, where switching at every step may be unstable but
any two switches are at least `τ` steps apart (`HasDwellTime`). Each mode `m` has its own
`V_m(x) = xᵀ P_m x`, and

* in every mode, `V_m(A_m x + B_m w) ≤ λ V_m(x) + κ |w|²` (the invariance matrix of
  `Englib.Control.InvariantEllipsoid`, one per mode), with `λ < 1`;
* a switch costs at most `jump ≥ 1`: `P_{m'} ≼ jump · P_m`;
* a level `ℓ > 0` with `jump · λ^τ ≤ 1` and `κ μ ≤ (1 − λ)(1 − jump λ^τ) ℓ`.

Then a motion that starts with `V(x[0]) ≤ ℓ` keeps `V(x[k]) ≤ jump · ℓ` forever, so every state
is bounded: `x[k]ᵢ² ≤ (P_{s(k)}⁻¹)ᵢᵢ · jump · ℓ`.

The proof follows the time since the last switch (`switchAge`): right after a switch the bound
is `jump · ℓ`; it shrinks at every step towards `(1 − jump λ^τ) ℓ`, and after `τ` steps it is
back to `ℓ`, ready for the next switch.

## Main definitions

* `switchAge s τ k`: the steps since the last switch before step `k` (`τ` before the first).
* `StateSpace.DisturbedDwellCert`, `StateSpace.DisturbedDwellCert.Valid` (decidable over
  `ℚ`).

## Main statements

* `switchAge_ge_of_dwell`: with dwell time `τ`, a switch happens only when the mode has
  lasted at least `τ` steps.
* `DisturbedDwellCert.Valid.bound`: `V_{s(k)}(x[k]) ≤ jump · ℓ` for every `k`.
* `DisturbedDwellCert.Valid.sq_le_inv`: `x[k]ᵢ² ≤ (P_{s(k)}⁻¹)ᵢᵢ · jump · ℓ`.

## Implementation notes

The rates are global (one `λ`, `κ`, `jump`). The bound is for the given modes and a switching
with dwell time `τ`, including the first switch counted from step `0` as if the first mode had
lasted `τ` steps already: the start `V(x[0]) ≤ ℓ` plays that role. Nothing is claimed for faster
switching.

## References

* [D. Liberzon, *Switching in Systems and Control*][liberzon2003switching]

## Tags

switched system, dwell time, bounded disturbance, ultimate bound, multiple Lyapunov functions

## Summary

- Contents: a closed loop that switches between modes at least `τ` steps apart, with bounded
  disturbances
- Results: from `V(x₀) ≤ ℓ`, **`V(x[k]) ≤ jump · ℓ` and `xᵢ² ≤ (P⁻¹)ᵢᵢ jump ℓ` at every step**

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

open Matrix

namespace Englib

section Age

variable {μ : Type} [DecidableEq μ]

/-- An age below `τ` comes from a real switch: `switchAge s τ k` steps before `k`. -/
theorem switchAge_lt {s : ℕ → μ} {τ : ℕ} {k : ℕ} (hk : switchAge s τ k < τ) :
    switchAge s τ k + 1 ≤ k ∧
      s (k - switchAge s τ k) ≠ s (k - switchAge s τ k - 1) := by
  induction k with
  | zero => simp [switchAge] at hk
  | succ k ih =>
    by_cases hsw : s (k + 1) ≠ s k
    · simp only [switchAge, hsw, ne_eq, not_false_eq_true, ↓reduceIte] at hk ⊢
      exact ⟨by omega, by simpa using hsw⟩
    · simp only [switchAge, hsw, ↓reduceIte] at hk ⊢
      obtain ⟨h1, h2⟩ := ih (by omega)
      refine ⟨by omega, ?_⟩
      rwa [show k + 1 - (switchAge s τ k + 1) = k - switchAge s τ k by omega]

/-- **With dwell time `τ`, a switch waits for the mode to have lasted `τ` steps**: if
`s (k + 1) ≠ s k`, then `τ ≤ switchAge s τ k + 1`. -/
theorem switchAge_ge_of_dwell {s : ℕ → μ} {τ : ℕ} (hs : HasDwellTime s τ) {k : ℕ}
    (hk : s (k + 1) ≠ s k) : τ ≤ switchAge s τ k + 1 := by
  by_contra hlt
  obtain ⟨h1, h2⟩ := switchAge_lt (s := s) (τ := τ) (k := k) (by omega)
  have := hs (k - switchAge s τ k - 1) k
    (by rwa [show k - switchAge s τ k - 1 + 1 = k - switchAge s τ k by omega]) hk
    (by omega)
  omega

end Age

namespace StateSpace

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {σ ι μ : Type} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]

/-- A dwell-time certificate with disturbances for the modes `G m` (see the module
docstring). -/
structure DisturbedDwellCert (μ σ ι K : Type) where
  /-- The Lyapunov matrix of each mode; `V_m(x) = xᵀ P_m x`. -/
  P : μ → Matrix σ σ K
  /-- Lower bound: `V_m(x) ≥ ε ‖x‖²`. -/
  eps : K
  /-- Decay per step in every mode. -/
  lam : K
  /-- Weight of the disturbance. -/
  kappa : K
  /-- Bound on `|w|²` at each step. -/
  mu : K
  /-- Cost of a switch: `V_{m'} ≤ jump · V_m`. -/
  jump : K
  /-- The level `ℓ`: from `V ≤ ℓ`, `V` stays below `jump · ℓ`. -/
  level : K
  /-- The dwell time `τ` (in steps). -/
  dwell : ℕ
  /-- Factors of `P_m − ε I`. -/
  L₁ : μ → Matrix σ σ K
  /-- Diagonals for `P_m − ε I`. -/
  D₁ : μ → σ → K
  /-- Factors of each mode's invariance matrix. -/
  L : μ → Matrix (σ ⊕ ι) (σ ⊕ ι) K
  /-- Diagonals for each mode's invariance matrix. -/
  D : μ → σ ⊕ ι → K
  /-- Factors of `jump · P_m − P_{m'}`. -/
  L₃ : μ → μ → Matrix σ σ K
  /-- Diagonals for `jump · P_m − P_{m'}`. -/
  D₃ : μ → μ → σ → K

namespace DisturbedDwellCert

/-- Validity of a dwell-time certificate with disturbances for the modes `G`. -/
def Valid (G : μ → StateSpace K σ ι ι) (c : DisturbedDwellCert μ σ ι K) : Prop :=
  0 < c.eps ∧ 0 ≤ c.lam ∧ c.lam < 1 ∧ 1 ≤ c.jump ∧ 0 < c.dwell ∧ 0 ≤ c.kappa ∧ 0 ≤ c.mu ∧
    0 < c.level ∧ c.jump * c.lam ^ c.dwell ≤ 1 ∧
    c.kappa * c.mu ≤ (1 - c.lam) * (1 - c.jump * c.lam ^ c.dwell) * c.level ∧
    (∀ m, PSDCert (c.P m - c.eps • 1) (c.L₁ m) (c.D₁ m)) ∧
    (∀ m, PSDCert (invMatrix (G m) (c.P m) c.lam c.kappa) (c.L m) (c.D m)) ∧
    ∀ m m', m ≠ m' → PSDCert (c.jump • c.P m - c.P m') (c.L₃ m m') (c.D₃ m m')

instance [Fintype μ] [DecidableEq μ] (G : μ → StateSpace K σ ι ι)
    (c : DisturbedDwellCert μ σ ι K) : Decidable (c.Valid G) :=
  by unfold Valid; infer_instance

variable {G : μ → StateSpace K σ ι ι} {c : DisturbedDwellCert μ σ ι K}

/-- `V_m ≥ 0`. -/
theorem Valid.quadForm_nonneg (h : c.Valid G) (m : μ) (x : σ → K) :
    0 ≤ quadForm (c.P m) x := by
  have := (h.2.2.2.2.2.2.2.2.2.2.1 m).nonneg x
  rw [quadForm_sub, quadForm_smul, quadForm_one] at this
  have hx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  nlinarith [h.1]

/-- One step in mode `m` under a disturbance with `|w|² ≤ μ`:
`V_m(A_m x + B_m w) ≤ λ V_m(x) + κ μ`. -/
theorem Valid.step (h : c.Valid G) (m : μ) (x : σ → K) {w : ι → K} (hw : w ⬝ᵥ w ≤ c.mu) :
    quadForm (c.P m) ((G m).step x w) ≤ c.lam * quadForm (c.P m) x + c.kappa * c.mu := by
  have := (h.2.2.2.2.2.2.2.2.2.2.2.1 m).nonneg (Sum.elim x w)
  rw [quadForm_invMatrix] at this
  nlinarith [mul_le_mul_of_nonneg_left hw h.2.2.2.2.2.1]

/-- A switch from `m` to `m'`: `V_{m'}(x) ≤ jump · V_m(x)`. -/
theorem Valid.switch (h : c.Valid G) {m m' : μ} (hm : m ≠ m') (x : σ → K) :
    quadForm (c.P m') x ≤ c.jump * quadForm (c.P m) x := by
  have := (h.2.2.2.2.2.2.2.2.2.2.2.2 m m' hm).nonneg x
  rw [quadForm_sub, quadForm_smul] at this
  linarith

/-- The bound after `a` steps in a mode: `ℓ` once the mode has lasted `τ` steps, and
`λ^a (jump ℓ − D) + D` before, with `D = (1 − jump λ^τ) ℓ`. -/
def ageBound (c : DisturbedDwellCert μ σ ι K) (a : ℕ) : K :=
  if c.dwell ≤ a then c.level
  else c.lam ^ a * (c.jump * c.level - (1 - c.jump * c.lam ^ c.dwell) * c.level) +
    (1 - c.jump * c.lam ^ c.dwell) * c.level

/-- The bound shrinks as the mode lasts: `λ · g(a) + κ μ ≤ g(a + 1)`. -/
theorem Valid.ageBound_step (h : c.Valid G) (a : ℕ) :
    c.lam * c.ageBound a + c.kappa * c.mu ≤ c.ageBound (a + 1) := by
  obtain ⟨-, hl0, hl1, hj, -, -, -, hlev, hθ, hc, -⟩ := h
  set θ := c.jump * c.lam ^ c.dwell
  set D := (1 - θ) * c.level
  have hD : 0 ≤ D := mul_nonneg (by linarith) hlev.le
  have hDl : D ≤ c.level := by
    have : 0 ≤ θ := mul_nonneg (by linarith) (pow_nonneg hl0 _)
    nlinarith
  have hcD : c.kappa * c.mu ≤ (1 - c.lam) * D := by
    calc c.kappa * c.mu ≤ (1 - c.lam) * (1 - θ) * c.level := hc
      _ = (1 - c.lam) * D := by ring
  unfold ageBound
  by_cases ha : c.dwell ≤ a
  · simp only [ha, show c.dwell ≤ a + 1 by omega, ↓reduceIte]
    nlinarith
  · simp only [ha, ↓reduceIte]
    by_cases ha1 : c.dwell ≤ a + 1
    · simp only [ha1, ↓reduceIte]
      have he : a + 1 = c.dwell := by omega
      have hlD : 0 ≤ c.lam ^ (a + 1) * D := mul_nonneg (pow_nonneg hl0 _) hD
      have key : c.lam ^ (a + 1) * (c.jump * c.level) = θ * c.level := by
        rw [he]; ring
      calc c.lam * (c.lam ^ a * (c.jump * c.level - D) + D) + c.kappa * c.mu
          ≤ c.lam ^ (a + 1) * (c.jump * c.level - D) + D := by
            rw [pow_succ]; nlinarith
        _ = θ * c.level - c.lam ^ (a + 1) * D + D := by rw [mul_sub, key]
        _ ≤ θ * c.level + D := by linarith
        _ = c.level := by ring
    · simp only [ha1, ↓reduceIte]
      rw [pow_succ]
      nlinarith

/-- The bound never exceeds `jump · ℓ`. -/
theorem Valid.ageBound_le (h : c.Valid G) (a : ℕ) : c.ageBound a ≤ c.jump * c.level := by
  obtain ⟨-, hl0, hl1, hj, -, -, -, hlev, hθ, -, -⟩ := h
  unfold ageBound
  split_ifs
  · nlinarith
  · have h1 : c.lam ^ a ≤ 1 := pow_le_one₀ hl0 hl1.le
    have h2 : 0 ≤ c.jump * c.level - (1 - c.jump * c.lam ^ c.dwell) * c.level := by
      have : 0 ≤ c.jump * c.lam ^ c.dwell := mul_nonneg (by linarith) (pow_nonneg hl0 _)
      nlinarith
    nlinarith

omit [IsStrictOrderedRing K] in
/-- Right after a switch the bound is `jump · ℓ`. -/
theorem Valid.ageBound_zero (h : c.Valid G) : c.ageBound 0 = c.jump * c.level := by
  unfold ageBound
  have : ¬ c.dwell ≤ 0 := by have := h.2.2.2.2.1; omega
  simp only [this, ↓reduceIte, pow_zero]
  ring

variable [DecidableEq μ]

/-- The invariant: `V_{s(k)}(x[k])` stays below the bound for the time since the last switch. -/
theorem Valid.le_ageBound (h : c.Valid G) {s : ℕ → μ} {x : ℕ → σ → K} {w : ℕ → ι → K}
    (hx : ∀ k, x (k + 1) = (G (s k)).step (x k) (w k)) (hw : ∀ k, w k ⬝ᵥ w k ≤ c.mu)
    (hs : HasDwellTime s c.dwell) (h0 : quadForm (c.P (s 0)) (x 0) ≤ c.level) (k : ℕ) :
    quadForm (c.P (s k)) (x k) ≤ c.ageBound (switchAge s c.dwell k) := by
  induction k with
  | zero => simpa [switchAge, ageBound] using h0
  | succ k ih =>
    have hstep := h.step (s k) (x k) (hw k)
    rw [← hx k] at hstep
    have hpre : quadForm (c.P (s k)) (x (k + 1)) ≤ c.ageBound (switchAge s c.dwell k + 1) :=
      hstep.trans ((add_le_add_left (mul_le_mul_of_nonneg_left ih h.2.1) _).trans
        (h.ageBound_step _))
    by_cases hsw : s (k + 1) ≠ s k
    · have hage := switchAge_ge_of_dwell hs hsw
      have hl : c.ageBound (switchAge s c.dwell k + 1) = c.level := by
        unfold ageBound; simp only [hage, ↓reduceIte]
      simp only [switchAge, hsw, ne_eq, not_false_eq_true, ↓reduceIte, h.ageBound_zero]
      calc quadForm (c.P (s (k + 1))) (x (k + 1))
          ≤ c.jump * quadForm (c.P (s k)) (x (k + 1)) := h.switch (Ne.symm hsw) _
        _ ≤ c.jump * c.level := mul_le_mul_of_nonneg_left (hl ▸ hpre) (by linarith [h.2.2.2.1])
    · rw [not_not] at hsw
      simp only [switchAge, hsw, ne_eq, not_true_eq_false, ↓reduceIte]
      exact hpre

omit [DecidableEq μ] in
/-- **Bounded under dwell time and disturbances**: from `V_{s(0)}(x[0]) ≤ ℓ`, for every
switching sequence with dwell time `τ` and every disturbance with `|w[k]|² ≤ μ`,
`V_{s(k)}(x[k]) ≤ jump · ℓ` at every step. -/
theorem Valid.bound (h : c.Valid G) {s : ℕ → μ} {x : ℕ → σ → K} {w : ℕ → ι → K}
    (hx : ∀ k, x (k + 1) = (G (s k)).step (x k) (w k)) (hw : ∀ k, w k ⬝ᵥ w k ≤ c.mu)
    (hs : HasDwellTime s c.dwell) (h0 : quadForm (c.P (s 0)) (x 0) ≤ c.level) (k : ℕ) :
    quadForm (c.P (s k)) (x k) ≤ c.jump * c.level := by
  classical
  exact (h.le_ageBound hx hw hs h0 k).trans (h.ageBound_le _)

omit [DecidableEq μ] in
/-- **Per-state bound**: with `P_m Q_m = 1` (`Q_m = P_m⁻¹`) for every mode,
`x[k]ᵢ² ≤ (Q_{s(k)})ᵢᵢ · jump · ℓ`. -/
theorem Valid.sq_le_inv (h : c.Valid G) {Q : μ → Matrix σ σ K} (hQ : ∀ m, c.P m * Q m = 1)
    {s : ℕ → μ} {x : ℕ → σ → K} {w : ℕ → ι → K}
    (hx : ∀ k, x (k + 1) = (G (s k)).step (x k) (w k)) (hw : ∀ k, w k ⬝ᵥ w k ≤ c.mu)
    (hs : HasDwellTime s c.dwell) (h0 : quadForm (c.P (s 0)) (x 0) ≤ c.level) (k : ℕ)
    (i : σ) : x k i ^ 2 ≤ Q (s k) i i * (c.jump * c.level) := by
  have hsymm : (c.P (s k))ᵀ = c.P (s k) := by
    have e := PSDCert.transpose_eq (h.2.2.2.2.2.2.2.2.2.2.1 (s k))
    rw [transpose_sub, transpose_smul, transpose_one] at e
    exact sub_left_inj.mp e
  exact (sq_le_inv_mul_quadForm hsymm (h.quadForm_nonneg _) (hQ _) _ i).trans
    (mul_le_mul_of_nonneg_left (h.bound hx hw hs h0 k)
      (inv_diag_nonneg (h.quadForm_nonneg _) (hQ _) i))

end DisturbedDwellCert

namespace DisturbedDwellCertQ

/-- The certificate over `ℚ` with the same entries. -/
def toCert {r n m : ℕ} (c : DisturbedDwellCertQ r n m) :
    DisturbedDwellCert (Fin r) (Fin n) (Fin m) ℚ :=
  ⟨c.P, c.eps, c.lam, c.kappa, c.mu, c.jump, c.level, c.dwell, c.L₁, c.D₁, c.L, c.D, c.L₃, c.D₃⟩

/-- The checker's `DisturbedDwellCertQ.Valid` (over `ℚ`, in `Defs`, written by hand) is
`DisturbedDwellCert.Valid`. -/
theorem valid_iff {r n m : ℕ} {G : Fin r → DLTIQ n m m} {c : DisturbedDwellCertQ r n m} :
    c.Valid G ↔ c.toCert.Valid (fun j => (G j).toDLTI) := by
  simp only [Valid, DisturbedDwellCert.Valid, toCert, InvariantEllipsoidCertQ.invMatrix_eq,
    MatQ.sub_eq, MatQ.smul_eq, MatQ.one_eq, MatQ.psdCert_iff]

end DisturbedDwellCertQ

end StateSpace

end Englib
