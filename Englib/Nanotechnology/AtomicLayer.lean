/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Nanotechnology.AtomicLayer.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Atomic layer deposition

Atomic layer deposition grows a film by a fixed thickness `g` per cycle (from the process).

## Main definitions

* `AtomicLayer.cycles`: `⌈t / g⌉`.

## Main statements

* `AtomicLayer.reaches`: **the film is at least `t` thick**.
* `AtomicLayer.cycles_least`: no fewer cycles reach it.

## Implementation notes

Steady growth per cycle (after the first cycles on a new surface).

## Tags

nanofabrication, atomic layer deposition, thin films

## Summary

- Contents: cycles of atomic layer deposition
- Results: **`⌈t / g⌉` cycles is the fewest that reaches the thickness `t`**

## Field

ANZSRC 2020 `401805`
-/

@[expose] public section

namespace Englib

namespace AtomicLayer

/-- Cycles to grow at least `t` at `g` per cycle. -/
def cycles (t g : ℚ) : ℕ := ⌈t / g⌉₊

/-- The checker's `cyclesQ` (over `ℚ`, in `Defs`, written by hand) is `cycles`. -/
theorem cyclesQ_eq (t g : ℚ) : cyclesQ t g = cycles t g := rfl

/-- **The film is at least `t` thick.** -/
theorem reaches {t g : ℚ} (hg : 0 < g) : t ≤ cycles t g * g := by
  unfold cycles
  have := Nat.le_ceil (t / g)
  rwa [div_le_iff₀ hg] at this

/-- No fewer cycles reach it. -/
theorem cycles_least {t g : ℚ} (hg : 0 < g) {n : ℕ} (h : t ≤ n * g) : cycles t g ≤ n := by
  unfold cycles
  rw [Nat.ceil_le, div_le_iff₀ hg]
  exact h

end AtomicLayer

end Englib
