/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Dynamics.Lyapunov.DwellTime.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Englib.Core.Dynamics.Lyapunov.Discrete
public import Englib.Core.MatQ

/-!
# Switching slowly enough: dwell time

A system that switches between several modes `x[k+1] = A_{s(k)} x[k]` (two controllers, gears,
operating points) can grow even when every mode is stable on its own, if it switches too often.
When no common Lyapunov matrix exists (`Englib.Core.Dynamics.Lyapunov.Switched`), stability can
still be proved for switching that is slow enough: each mode `m` has its own
`V_m(x) = xᵀ P_m x`, and

* every step shrinks the active `V` by at least `λ`: `A_mᵀ P_m A_m ≼ λ P_m`;
* a switch costs at most a factor `jump ≥ 1`: `P_{m'} ≼ jump · P_m` for `m ≠ m'`;
* `θ = jump · λ^τ < 1`: what is lost at a switch is won back in `τ` steps.

Then, when the number of switches before step `k` is at most `N₀ + k / τ` (on average a mode
lasts at least `τ` steps: an **average dwell time** `τ` with chatter bound `N₀`),
`V(x[k]) ≤ jump^{N₀} θ^{⌊k/τ⌋} V(x[0])`. Two switches at least `τ` steps apart always give
`N₀ = 1` (`switchCount_le_of_dwell`).

## Main definitions

* `switchCount s k`: the number of switches of `s` before step `k`.
* `HasDwellTime s τ`: any two switches are at least `τ` steps apart.
* `StateSpace.DwellTimeCert`, `StateSpace.DwellTimeCert.Valid` (decidable over `ℚ`).

## Main statements

* `switchCount_le_of_dwell`: with dwell time `τ > 0`, `switchCount s k ≤ 1 + k / τ`.
* `DwellTimeCert.Valid.le_switches`: `V(x[k]) ≤ jump^{switchCount s k} λᵏ V(x[0])` for every
  switching sequence.
* `DwellTimeCert.Valid.decay`: with average dwell time, `V(x[k]) ≤ jump^{N₀} θ^{⌊k/τ⌋} V(x[0])`.
* `DwellTimeCert.Valid.decay_of_dwell`: with dwell time `τ`, `V(x[k]) ≤ jump θ^{⌊k/τ⌋} V(x[0])`.
* `DwellTimeCert.Valid.sq_le_of_dwell`: then `ε x[k]ᵢ² ≤ jump θ^{⌊k/τ⌋} V(x[0])`.

## Implementation notes

`V(x[k])` means the function of the mode active at step `k`. The rates are global (one `λ`,
one `jump`); a certificate with mode-dependent rates can use the largest ones. The condition is
sufficient, not necessary: a shorter dwell time may also be stable.

## References

* [D. Liberzon, *Switching in Systems and Control*][liberzon2003switching]

## Tags

switched system, dwell time, average dwell time, multiple Lyapunov functions, certificate

## Summary

- Contents: switching slowly enough: one Lyapunov matrix per mode, a cost per switch, a dwell time
  `τ`
- Results: switches `τ` apart give at most `1 + k/τ` switches; **`V(x[k]) ≤ jump θ^{⌊k/τ⌋}
  V(x[0])`** with dwell time, and with average dwell time
-/

@[expose] public section

open Matrix Finset

namespace Englib

section Count

variable {μ : Type} [DecidableEq μ]

/-- The number of switches of `s` before step `k`: the `j < k` with `s (j + 1) ≠ s j`. -/
def switchCount (s : ℕ → μ) (k : ℕ) : ℕ :=
  ∑ j ∈ range k, if s (j + 1) ≠ s j then 1 else 0

/-- The checker's `switchCountQ` (over `ℚ`, in `Defs`) is `switchCount`. -/
theorem switchCountQ_eq (s : ℕ → μ) (k : ℕ) :
    switchCountQ s k = switchCount s k :=
  by simp only [switchCountQ, switchCount, Fin.sum_ofFn, Finset.sum_range]

theorem switchCount_zero (s : ℕ → μ) : switchCount s 0 = 0 := by simp [switchCount]

theorem switchCount_succ (s : ℕ → μ) (k : ℕ) :
    switchCount s (k + 1) = switchCount s k + if s (k + 1) ≠ s k then 1 else 0 :=
  sum_range_succ _ _

theorem switchCount_mono (s : ℕ → μ) {k l : ℕ} (h : k ≤ l) :
    switchCount s k ≤ switchCount s l :=
  sum_le_sum_of_subset_of_nonneg (range_subset_range.2 h) fun _ _ _ => Nat.zero_le _

/-- With dwell time `τ`, a window of `τ` steps holds at most one switch. -/
theorem switchCount_add_le {s : ℕ → μ} {τ : ℕ} (hs : HasDwellTime s τ) (k : ℕ) :
    switchCount s (k + τ) ≤ switchCount s k + 1 := by
  unfold switchCount
  rw [← sum_range_add_sum_Ico _ (Nat.le_add_right k τ)]
  refine Nat.add_le_add_left ?_ _
  rw [sum_boole, Nat.cast_id]
  refine card_le_one.2 fun a ha b hb => ?_
  simp only [mem_filter, mem_Ico] at ha hb
  rcases lt_trichotomy a b with hab | hab | hab
  · have := hs a b ha.2 hb.2 hab
    omega
  · exact hab
  · have := hs b a hb.2 ha.2 hab
    omega

/-- **Dwell time gives average dwell time**: with dwell time `τ > 0`, there are at most
`1 + k / τ` switches before step `k`. -/
theorem switchCount_le_of_dwell {s : ℕ → μ} {τ : ℕ} (hs : HasDwellTime s τ) (hτ : 0 < τ)
    (k : ℕ) : switchCount s k ≤ 1 + k / τ := by
  have base : ∀ r, r ≤ τ → switchCount s r ≤ 1 := fun r hr =>
    (switchCount_mono s hr).trans (by simpa [switchCount_zero] using switchCount_add_le hs 0)
  have step : ∀ q r, r ≤ τ → switchCount s (τ * q + r) ≤ 1 + q := by
    intro q r hr
    induction q with
    | zero => simpa using base r hr
    | succ q ih =>
      have := switchCount_add_le hs (τ * q + r)
      rw [show τ * (q + 1) + r = τ * q + r + τ by ring]
      omega
  have := step (k / τ) (k % τ) (Nat.mod_lt k hτ).le
  rwa [Nat.div_add_mod] at this

end Count

namespace StateSpace

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {σ μ : Type} [Fintype σ] [DecidableEq σ] [DecidableEq μ]

/-- A dwell-time certificate for the modes `A m` (see the module docstring). -/
structure DwellTimeCert (μ σ K : Type) where
  /-- The Lyapunov matrix of each mode; `V_m(x) = xᵀ P_m x`. -/
  P : μ → Matrix σ σ K
  /-- Lower bound: `V_m(x) ≥ ε ‖x‖²`. -/
  eps : K
  /-- Contraction per step in every mode: `V_m(A_m x) ≤ λ V_m(x)`. -/
  lam : K
  /-- Cost of a switch: `V_{m'} ≤ jump · V_m`. -/
  jump : K
  /-- The dwell time `τ` (in steps). -/
  dwell : ℕ
  /-- Factors of `P_m − ε I`. -/
  L₁ : μ → Matrix σ σ K
  /-- Diagonals for `P_m − ε I`. -/
  D₁ : μ → σ → K
  /-- Factors of `λ P_m − A_mᵀ P_m A_m`. -/
  L₂ : μ → Matrix σ σ K
  /-- Diagonals for `λ P_m − A_mᵀ P_m A_m`. -/
  D₂ : μ → σ → K
  /-- Factors of `jump · P_m − P_{m'}` (from `m` to `m'`). -/
  L₃ : μ → μ → Matrix σ σ K
  /-- Diagonals for `jump · P_m − P_{m'}`. -/
  D₃ : μ → μ → σ → K

namespace DwellTimeCert

/-- Validity of a dwell-time certificate for the modes `A`. -/
def Valid (A : μ → Matrix σ σ K) (c : DwellTimeCert μ σ K) : Prop :=
  0 < c.eps ∧ 0 ≤ c.lam ∧ c.lam ≤ 1 ∧ 1 ≤ c.jump ∧ 0 < c.dwell ∧
    c.jump * c.lam ^ c.dwell < 1 ∧
    (∀ m, PSDCert (c.P m - c.eps • 1) (c.L₁ m) (c.D₁ m)) ∧
    (∀ m, PSDCert (c.lam • c.P m - (A m)ᵀ * c.P m * A m) (c.L₂ m) (c.D₂ m)) ∧
    ∀ m m', m ≠ m' → PSDCert (c.jump • c.P m - c.P m') (c.L₃ m m') (c.D₃ m m')

instance [Fintype μ] (A : μ → Matrix σ σ K) (c : DwellTimeCert μ σ K) :
    Decidable (c.Valid A) :=
  by unfold Valid; infer_instance

/-- The decay per `τ` steps, `θ = jump · λ^τ`. -/
def theta (c : DwellTimeCert μ σ K) : K := c.jump * c.lam ^ c.dwell

variable {A : μ → Matrix σ σ K} {c : DwellTimeCert μ σ K}

omit [DecidableEq μ] in
/-- `ε ‖x‖² ≤ V_m(x)`. -/
theorem Valid.lower (h : c.Valid A) (m : μ) (x : σ → K) :
    c.eps * (x ⬝ᵥ x) ≤ quadForm (c.P m) x := by
  have := (h.2.2.2.2.2.2.1 m).nonneg x
  rw [quadForm_sub, quadForm_smul, quadForm_one] at this
  linarith

omit [DecidableEq μ] in
/-- `V_m ≥ 0`. -/
theorem Valid.quadForm_nonneg (h : c.Valid A) (m : μ) (x : σ → K) :
    0 ≤ quadForm (c.P m) x := by
  have hx : 0 ≤ x ⬝ᵥ x := sum_nonneg fun i _ => mul_self_nonneg (x i)
  exact le_trans (mul_nonneg h.1.le hx) (h.lower m x)

omit [DecidableEq μ] in
/-- One step in mode `m`: `V_m(A_m x) ≤ λ V_m(x)`. -/
theorem Valid.step (h : c.Valid A) (m : μ) (x : σ → K) :
    quadForm (c.P m) (A m *ᵥ x) ≤ c.lam * quadForm (c.P m) x := by
  have := (h.2.2.2.2.2.2.2.1 m).nonneg x
  rw [quadForm_sub, quadForm_smul, ← quadForm_mulVec] at this
  linarith

omit [DecidableEq μ] in
/-- A switch from `m` to `m'`: `V_{m'}(x) ≤ jump · V_m(x)`. -/
theorem Valid.switch (h : c.Valid A) {m m' : μ} (hm : m ≠ m') (x : σ → K) :
    quadForm (c.P m') x ≤ c.jump * quadForm (c.P m) x := by
  have := (h.2.2.2.2.2.2.2.2 m m' hm).nonneg x
  rw [quadForm_sub, quadForm_smul] at this
  linarith

/-- **For every switching sequence**: if `x[k+1] = A_{s(k)} x[k]`, then
`V_{s(k)}(x[k]) ≤ jump^{switchCount s k} λᵏ V_{s(0)}(x[0])`. -/
theorem Valid.le_switches (h : c.Valid A) {s : ℕ → μ} {x : ℕ → σ → K}
    (hx : ∀ k, x (k + 1) = A (s k) *ᵥ x k) (k : ℕ) :
    quadForm (c.P (s k)) (x k) ≤
      c.jump ^ switchCount s k * c.lam ^ k * quadForm (c.P (s 0)) (x 0) := by
  induction k with
  | zero => simp [switchCount_zero]
  | succ k ih =>
    have hstep := h.step (s k) (x k)
    rw [← hx k] at hstep
    have hj := h.2.2.2.1
    have hl := h.2.1
    have hV := h.quadForm_nonneg (s k) (x k)
    rw [switchCount_succ]
    by_cases hsw : s (k + 1) ≠ s k
    · simp only [hsw, ne_eq, not_false_eq_true, ↓reduceIte]
      have hs := h.switch (Ne.symm hsw) (x (k + 1))
      calc quadForm (c.P (s (k + 1))) (x (k + 1))
          ≤ c.jump * quadForm (c.P (s k)) (x (k + 1)) := hs
        _ ≤ c.jump * (c.lam * quadForm (c.P (s k)) (x k)) :=
            mul_le_mul_of_nonneg_left hstep (by linarith)
        _ ≤ c.jump * (c.lam * (c.jump ^ switchCount s k * c.lam ^ k *
              quadForm (c.P (s 0)) (x 0))) := by gcongr
        _ = _ := by ring
    · simp only [hsw, ↓reduceIte, add_zero]
      rw [not_not] at hsw
      rw [hsw]
      calc quadForm (c.P (s k)) (x (k + 1)) ≤ c.lam * quadForm (c.P (s k)) (x k) := hstep
        _ ≤ c.lam * (c.jump ^ switchCount s k * c.lam ^ k * quadForm (c.P (s 0)) (x 0)) :=
            mul_le_mul_of_nonneg_left ih hl
        _ = _ := by ring

omit [Fintype σ] [DecidableEq σ] [DecidableEq μ] in
/-- The arithmetic behind the dwell-time bound: `N ≤ N₀ + q` switches over `k ≥ τ q` steps
cost at most `jump^{N₀} θ^q`. -/
theorem pow_mul_pow_le (h0 : 0 ≤ c.lam) (h1 : c.lam ≤ 1) (hj : 1 ≤ c.jump) {N N₀ k : ℕ}
    (hN : N ≤ N₀ + k / c.dwell) :
    c.jump ^ N * c.lam ^ k ≤ c.jump ^ N₀ * c.theta ^ (k / c.dwell) := by
  set q := k / c.dwell
  set b := min N q
  have hb : b ≤ q := min_le_right _ _
  have ha : N - b ≤ N₀ := by omega
  have hNb : N = (N - b) + b := by omega
  have hlt : c.lam ^ c.dwell ≤ c.theta := by
    unfold theta
    nlinarith [pow_nonneg h0 c.dwell]
  have hθ : 0 ≤ c.theta := (pow_nonneg h0 _).trans hlt
  have hk : c.dwell * q ≤ k := Nat.mul_div_le k c.dwell
  calc c.jump ^ N * c.lam ^ k
      ≤ c.jump ^ N * c.lam ^ (c.dwell * q) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0 h1 hk)
          (pow_nonneg (by linarith) _)
    _ = c.jump ^ (N - b) * ((c.jump * c.lam ^ c.dwell) ^ b *
          (c.lam ^ c.dwell) ^ (q - b)) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
        conv_lhs => rw [hNb, pow_add, show c.dwell * q = c.dwell * b + c.dwell * (q - b) by
          rw [← mul_add, Nat.add_sub_cancel' hb], pow_add]
        ring
    _ ≤ c.jump ^ N₀ * (c.theta ^ b * c.theta ^ (q - b)) := by
        have e1 : c.jump ^ (N - b) ≤ c.jump ^ N₀ := pow_le_pow_right₀ hj ha
        have e2 : (c.lam ^ c.dwell) ^ (q - b) ≤ c.theta ^ (q - b) :=
          pow_le_pow_left₀ (pow_nonneg h0 _) hlt _
        have e3 : (c.jump * c.lam ^ c.dwell) ^ b = c.theta ^ b := rfl
        rw [e3]
        have p1 : 0 ≤ c.theta ^ b := pow_nonneg hθ _
        have p2 : 0 ≤ (c.lam ^ c.dwell) ^ (q - b) := pow_nonneg (pow_nonneg h0 _) _
        have p3 : 0 ≤ c.jump ^ (N - b) := pow_nonneg (by linarith) _
        calc c.jump ^ (N - b) * (c.theta ^ b * (c.lam ^ c.dwell) ^ (q - b))
            ≤ c.jump ^ N₀ * (c.theta ^ b * (c.lam ^ c.dwell) ^ (q - b)) :=
              mul_le_mul_of_nonneg_right e1 (mul_nonneg p1 p2)
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 p1)
              (pow_nonneg (by linarith) _)
    _ = c.jump ^ N₀ * c.theta ^ q := by rw [← pow_add, Nat.add_sub_cancel' hb]

/-- **Average dwell time**: if at most `N₀ + k / τ` switches happen before each step `k`,
`V_{s(k)}(x[k]) ≤ jump^{N₀} θ^{⌊k/τ⌋} V_{s(0)}(x[0])`, with `θ = jump λ^τ < 1`. -/
theorem Valid.decay (h : c.Valid A) {s : ℕ → μ} {x : ℕ → σ → K}
    (hx : ∀ k, x (k + 1) = A (s k) *ᵥ x k) {N₀ : ℕ}
    (hs : ∀ k, switchCount s k ≤ N₀ + k / c.dwell) (k : ℕ) :
    quadForm (c.P (s k)) (x k) ≤
      c.jump ^ N₀ * c.theta ^ (k / c.dwell) * quadForm (c.P (s 0)) (x 0) :=
  (h.le_switches hx k).trans (mul_le_mul_of_nonneg_right
    (pow_mul_pow_le h.2.1 h.2.2.1 h.2.2.2.1 (hs k)) (h.quadForm_nonneg _ _))

omit [DecidableEq μ] in
/-- **Dwell time**: if any two switches are at least `τ` steps apart,
`V_{s(k)}(x[k]) ≤ jump · θ^{⌊k/τ⌋} V_{s(0)}(x[0])`. -/
theorem Valid.decay_of_dwell (h : c.Valid A) {s : ℕ → μ} {x : ℕ → σ → K}
    (hx : ∀ k, x (k + 1) = A (s k) *ᵥ x k) (hs : HasDwellTime s c.dwell) (k : ℕ) :
    quadForm (c.P (s k)) (x k) ≤
      c.jump * c.theta ^ (k / c.dwell) * quadForm (c.P (s 0)) (x 0) := by
  classical
  simpa using h.decay hx (N₀ := 1) (switchCount_le_of_dwell hs h.2.2.2.2.1) k

omit [DecidableEq μ] in
/-- **Transient bound with dwell time**: `ε x[k]ᵢ² ≤ jump · θ^{⌊k/τ⌋} V_{s(0)}(x[0])`. -/
theorem Valid.sq_le_of_dwell (h : c.Valid A) {s : ℕ → μ} {x : ℕ → σ → K}
    (hx : ∀ k, x (k + 1) = A (s k) *ᵥ x k) (hs : HasDwellTime s c.dwell) (k : ℕ) (i : σ) :
    c.eps * x k i ^ 2 ≤ c.jump * c.theta ^ (k / c.dwell) * quadForm (c.P (s 0)) (x 0) := by
  have hi : x k i ^ 2 ≤ x k ⬝ᵥ x k := by
    rw [sq]
    exact single_le_sum (f := fun j => x k j * x k j) (fun j _ => mul_self_nonneg _)
      (mem_univ i)
  calc c.eps * x k i ^ 2 ≤ c.eps * (x k ⬝ᵥ x k) := mul_le_mul_of_nonneg_left hi h.1.le
    _ ≤ quadForm (c.P (s k)) (x k) := h.lower _ _
    _ ≤ _ := h.decay_of_dwell hx hs k

end DwellTimeCert

namespace DwellTimeCertQ

/-- The certificate over `ℚ` with the same entries. -/
def toCert {m n : ℕ} (c : DwellTimeCertQ m n) : DwellTimeCert (Fin m) (Fin n) ℚ :=
  ⟨c.P, c.eps, c.lam, c.jump, c.dwell, c.L₁, c.D₁, c.L₂, c.D₂, c.L₃, c.D₃⟩

/-- The checker's `DwellTimeCertQ.Valid` (over `ℚ`, in `Defs`, written by hand) is
`DwellTimeCert.Valid`. -/
theorem valid_iff {m n : ℕ} {A : Fin m → Fin n → Fin n → ℚ} {c : DwellTimeCertQ m n} :
    c.Valid A ↔ c.toCert.Valid (fun j => MatQ.asMat (A j)) := by
  simp only [Valid, DwellTimeCert.Valid, toCert, decayMatrix, MatQ.sub_eq, MatQ.smul_eq,
    MatQ.one_eq, MatQ.mul_eq, MatQ.transpose_eq, MatQ.psdCert_iff]

end DwellTimeCertQ

end StateSpace

end Englib
