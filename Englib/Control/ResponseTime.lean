/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Englib.Control.Delay
public import Englib.Control.ResponseTime.Defs
public import Englib.Core.MatQ

/-!
# From the response time of a control task to the delay of the loop

A timing analysis of a controller's code gives a bound `R` on its **response time**: from the
sampling instant at which it reads the state to the moment its command is ready (execution,
preemptions, communication). This module turns that bound into the delays of the control loop,
so that a stability certificate for those delays (`StateSpace.jitterLoop`) covers every run
whose response times stay within `R`.

**Assumptions** (they describe the implementation, and must be checked for it):

* the state is sampled at the instants `k h`, `h > 0`;
* the command computed from the sample at `k h` is ready at `k h + r_k`, with `0 < r_k ≤ R`;
* the actuator takes a command at the first sampling instant at or after it is ready, so after
  `d_k = ⌈r_k / h⌉` samples (`delaySamples`);
* at each sampling instant it applies the **latest** command that is ready (`held`), and holds
  it until the next instant.

Then, at every step `t ≥ D` with `D = ⌈R / h⌉`, the command applied was computed between `1`
and `D` samples earlier (`held_bounds`), even when response times vary from one step to the
next and commands overtake each other. So the loop is one of the modes of
`jitterLoop A B K D` at each step, and a Lyapunov certificate common to them bounds every state
(`responseTime_sq_le`).

## Main definitions

* `ResponseTime.delaySamples h r`: `⌈r / h⌉`, the samples until a command with response time
  `r` is applied.
* `ResponseTime.held d t`: the step whose command the actuator applies at step `t`.

## Main statements

* `ResponseTime.one_le_delaySamples`, `ResponseTime.delaySamples_le`: a response time in
  `(0, R]` gives a delay between `1` and `⌈R / h⌉` samples.
* `ResponseTime.ready_le`, `ResponseTime.lt_ready`: the command is applied at the first
  sampling instant at or after it is ready.
* `ResponseTime.held_bounds`: the command applied at step `t ≥ D` was computed `1` to `D`
  samples earlier.
* `ResponseTime.responseTime_sq_le`: a Lyapunov certificate common to the modes of
  `jitterLoop A B K ⌈R / h⌉` bounds every state, for every sequence of response times in
  `(0, R]`.

## Implementation notes

Response times are numbers of an ordered field with a ceiling (`ℚ` for certificates); the
bound `R` must cover every run (a worst-case response time, not a measured average). A command
that is never ready, or ready later than `R`, is outside the model. The first `D` steps, before
the first command arrives, are not covered: the bound starts from the state at step `D`.

## Tags

response time, worst-case execution time, sampled-data control, delay, jitter

## Summary

- Contents: from a bound on the response time of a control task to the delays of the loop: the
  latest command ready is applied at each sample
- Results: **a response time in `(0, R]` gives a delay of `1` to `⌈R / h⌉` samples at every
  step**, also when commands overtake each other; **a certificate for those delays bounds every
  state** for every sequence of response times

## Field

ANZSRC 2020 `400705`
-/

@[expose] public section

open Matrix

namespace Englib

namespace ResponseTime

section Samples

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [FloorSemiring F]

/-- The samples until a command is applied: `⌈r / h⌉`, for a response time `r` and a sampling
period `h`. -/
def delaySamples (h r : F) : ℕ := ⌈r / h⌉₊

/-- **A positive response time gives at least one sample of delay.** -/
theorem one_le_delaySamples {h r : F} (hh : 0 < h) (hr : 0 < r) : 1 ≤ delaySamples h r :=
  Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (div_pos hr hh)))

/-- **A response time at most `R` gives at most `⌈R / h⌉` samples of delay.** -/
theorem delaySamples_le {h r R : F} (hh : 0 < h) (hr : r ≤ R) :
    delaySamples h r ≤ delaySamples h R :=
  Nat.ceil_mono (div_le_div_of_nonneg_right hr hh.le)

/-- The command is ready by the instant it is applied: `r ≤ ⌈r / h⌉ h`. -/
theorem ready_le {h r : F} (hh : 0 < h) : r ≤ delaySamples h r * h := by
  have := Nat.le_ceil (r / h)
  rwa [div_le_iff₀ hh] at this

/-- That instant is the first one: the one before it, `(⌈r / h⌉ − 1) h`, is earlier than `r`. -/
theorem lt_ready {h r : F} (hh : 0 < h) (hr : 0 < r) :
    ((delaySamples h r : F) - 1) * h < r := by
  have := Nat.ceil_lt_add_one (div_pos hr hh).le
  rw [delaySamples]
  have h2 : (⌈r / h⌉₊ : F) - 1 < r / h := by linarith
  rwa [lt_div_iff₀ hh] at h2

end Samples

/-- The step whose command the actuator applies at step `t`: the latest `k ≤ t` whose command
is ready, `k + d k ≤ t`, for the delays `d` (in samples). -/
def held (d : ℕ → ℕ) (t : ℕ) : ℕ := Nat.findGreatest (fun k => k + d k ≤ t) t

/-- **The command applied was computed `1` to `D` samples earlier**: with every delay between
`1` and `D` samples, at every step `t ≥ D`, `held d t ≤ t − 1` and `t − D ≤ held d t`. -/
theorem held_bounds {d : ℕ → ℕ} {D : ℕ} (hd : ∀ k, 1 ≤ d k ∧ d k ≤ D) {t : ℕ} (ht : D ≤ t) :
    held d t + 1 ≤ t ∧ t ≤ held d t + D := by
  have hP : t - D + d (t - D) ≤ t := by have := (hd (t - D)).2; omega
  have hle : t - D ≤ held d t := Nat.le_findGreatest (Nat.sub_le t D) hP
  have hspec : held d t + d (held d t) ≤ t :=
    Nat.findGreatest_spec (P := fun k => k + d k ≤ t) (Nat.sub_le t D) hP
  have := (hd (held d t)).1
  omega

section Loop

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {σ ι : Type} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [FloorSemiring F]

/-- **Every state is bounded, for every sequence of response times**: let `D = ⌈R / h⌉` and let
a Lyapunov certificate be common to the `D` modes of `jitterLoop A B K D`. If every response time
`r k` is in `(0, R]` and, from step `D` on, the plant receives at each step the latest command
ready (`x[t+1] = A x[t] + B K x[held t]`), then
`x[k+D]ᵢ² ≤ ρᵏ V(z[0]) / ε`, with `z[0]` the state at step `D` and the commands computed
before it. -/
theorem responseTime_sq_le {A : Matrix σ σ K} {B : Matrix σ ι K} {Kg : Matrix ι σ K}
    {h R : F} (hh : 0 < h) {c : StateSpace.SwitchedLyapunovCert (Fin (delaySamples h R))
      (σ ⊕ Fin (delaySamples h R) × ι) K}
    (hc : c.Valid (StateSpace.jitterLoop A B Kg (delaySamples h R))) {r : ℕ → F}
    (hr : ∀ k, 0 < r k ∧ r k ≤ R) {x : ℕ → σ → K}
    (hx : ∀ t, delaySamples h R ≤ t →
      x (t + 1) = A *ᵥ x t + B *ᵥ (Kg *ᵥ x (held (fun k => delaySamples h (r k)) t)))
    (k : ℕ) (i : σ) :
    x (k + delaySamples h R) i ^ 2 ≤
      c.rho ^ k * quadForm c.P (StateSpace.jitterState Kg (delaySamples h R) x 0) / c.eps := by
  set D := delaySamples h R
  set d : ℕ → ℕ := fun k => delaySamples h (r k)
  have hd : ∀ k, 1 ≤ d k ∧ d k ≤ D := fun k =>
    ⟨one_le_delaySamples hh (hr k).1, delaySamples_le hh (hr k).2⟩
  have hb : ∀ k, held d (k + D) + 1 ≤ k + D ∧ k + D ≤ held d (k + D) + D := fun k =>
    held_bounds hd (Nat.le_add_left D k)
  let s : ℕ → Fin D := fun k => ⟨k + D - held d (k + D) - 1, by have := hb k; omega⟩
  refine StateSpace.SwitchedLyapunovCert.Valid.jitter_sq_le hc (s := s) (fun k => ?_) k i
  have e : k + D - 1 - (s k).val = held d (k + D) := by
    have := hb k
    simp only [s]
    omega
  rw [e]
  exact hx (k + D) (Nat.le_add_left D k)

end Loop

section Bridges

/-- The checker's `delaySamplesQ` (over `ℚ`, in `Defs`, written by hand) is `delaySamples`. -/
theorem delaySamplesQ_eq (h r : ℚ) : delaySamplesQ h r = delaySamples h r := by
  rw [delaySamples, ← Int.ceil_toNat]
  rfl

/-- The checker's `jitterLoopQ` (over `ℚ`, in `Defs`, written by hand) is
`StateSpace.jitterLoop`. -/
theorem jitterLoopQ_eq {n m : ℕ} (A : Fin n → Fin n → ℚ) (B : Fin n → Fin m → ℚ)
    (Kg : Fin m → Fin n → ℚ) (D : ℕ) (d : Fin D) :
    MatQ.asMat (jitterLoopQ A B Kg D d) = StateSpace.jitterLoop A B Kg D d := by
  funext r c
  rcases r with i | ⟨s, a⟩ <;> rcases c with j | ⟨t, b⟩ <;> rfl

end Bridges

end ResponseTime

end Englib
