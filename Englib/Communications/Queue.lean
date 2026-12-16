/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Communications.Queue.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Single-server queues

Packets arriving at the rate `λ` at a server of rate `μ > λ` (M/M/1 queue) spend on average
`W = 1 / (μ − λ)` in the system and number `L = ρ / (1 − ρ)` with `ρ = λ / μ`. Little's law
`L = λ W` holds, and more traffic means more delay.

## Main definitions

* `Queue.delay`.
* `Queue.number`.

## Main statements

* `Queue.little`: **Little's law**, `L = λ W`.
* `Queue.delay_mono`: **more traffic, more delay**.

## Implementation notes

Poisson arrivals and exponential service, one server, an infinite buffer; real traffic is
burstier and its delays longer.

## Tags

M/M/1 queue, Little's law, delay, network

## Summary

- Contents: delay in a single-server queue
- Results: **Little's law; more traffic, more delay**

## Field

ANZSRC 2020 `400604`
-/

@[expose] public section

namespace Englib

namespace Queue

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Mean time in the system: arrival rate `l`, service rate `m`. -/
def delay (l m : K) : K := 1 / (m - l)

/-- The checker's `delayQ` (over `ℚ`, in `Defs`) is `delay`. -/
theorem delayQ_eq (l m : ℚ) :
    delayQ l m = delay l m := rfl

/-- Mean number in the system. -/
def number (l m : K) : K := (l / m) / (1 - l / m)

/-- The checker's `numberQ` (over `ℚ`, in `Defs`) is `number`. -/
theorem numberQ_eq (l m : ℚ) :
    numberQ l m = number l m := rfl

/-- **Little's law**: `L = λ W`. -/
theorem little {l m : K} (hm : 0 < m) (h : l < m) : number l m = l * delay l m := by
  unfold number delay
  have h1 : m - l ≠ 0 := by linarith
  have h2 : 1 - l / m = (m - l) / m := by field_simp
  rw [h2]
  field_simp

/-- **More traffic, more delay.** -/
theorem delay_mono {l l' m : K} (h : l ≤ l') (h' : l' < m) : delay l m ≤ delay l' m :=
  one_div_le_one_div_of_le (by linarith) (by linarith)

end Queue

end Englib
