/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Elementary.CosPi.Defs
public import Englib.Core.Elementary.RatAbs
public import Englib.Core.Elementary.Trig

/-!
# Exact bounds for `cos (π c)`

Modes of vibration, Fourier series and manufactured solutions use `cos (k π x)` at rational
points `x`, where the angle `k π x` is not a fraction. Its cosine lies within
`|c| (piHi − piLo)` of the cosine of the fraction `piLo c` (the cosine is 1-Lipschitz), and the
bounds of `Englib.Core.Elementary.Trig` apply to that one.

## Main definitions

* `TrigBounds.cosPiLo c`, `TrigBounds.cosPiHi c`: fractions around `cos (π c)`.

## Main statements

* `TrigBounds.cosPiLo_le`, `TrigBounds.le_cosPiHi`: **`cosPiLo c ≤ cos (π c) ≤ cosPiHi c`**.

## Tags

cosine, pi, interval arithmetic, verified bounds

## Summary

- Contents: exact bounds for `cos (π c)` at a fraction `c`
- Results: **`cos (π c)` within about `10⁻¹⁹ (1 + |c|)`**
-/

@[expose] public section

namespace Englib

namespace TrigBounds

/-- A fraction below `cos (π c)`. -/
def cosPiLo (c : ℚ) : ℚ := cosLo (piLo * c) - |c| * (piHi - piLo)

/-- The checker's `cosPiLoQ` (over `ℚ`, in `Defs`) is `cosPiLo`. -/
theorem cosPiLoQ_eq (c : ℚ) :
    cosPiLoQ c = cosPiLo c :=
  by simp only [cosPiLoQ, cosPiLo, Englib.TrigBounds.cosLoQ_eq, Rat.abs_eq_abs]

/-- A fraction above `cos (π c)`. -/
def cosPiHi (c : ℚ) : ℚ := cosHi (piLo * c) + |c| * (piHi - piLo)

/-- The checker's `cosPiHiQ` (over `ℚ`, in `Defs`) is `cosPiHi`. -/
theorem cosPiHiQ_eq (c : ℚ) :
    cosPiHiQ c = cosPiHi c :=
  by simp only [cosPiHiQ, cosPiHi, Englib.TrigBounds.cosHiQ_eq, Rat.abs_eq_abs]

lemma abs_cos_pi_sub_le (c : ℚ) :
    |Real.cos (Real.pi * c) - Real.cos ((piLo * c : ℚ) : ℝ)| ≤ ((|c| * (piHi - piLo) : ℚ) : ℝ) := by
  refine (Real.abs_cos_sub_cos_le _ _).trans ?_
  have h1 := piLo_lt
  have h2 := lt_piHi
  push_cast
  rw [← sub_mul, abs_mul, mul_comm]
  gcongr
  rw [abs_of_pos (by linarith)]
  linarith

/-- **`cosPiLo c ≤ cos (π c)`.** -/
theorem cosPiLo_le (c : ℚ) : (cosPiLo c : ℝ) ≤ Real.cos (Real.pi * c) := by
  have h := abs_cos_pi_sub_le c
  have h' := cosLo_le (piLo * c)
  unfold cosPiLo
  push_cast at h h' ⊢
  linarith [(abs_le.1 h).1]

/-- **`cos (π c) ≤ cosPiHi c`.** -/
theorem le_cosPiHi (c : ℚ) : Real.cos (Real.pi * c) ≤ (cosPiHi c : ℝ) := by
  have h := abs_cos_pi_sub_le c
  have h' := le_cosHi (piLo * c)
  unfold cosPiHi
  push_cast at h h' ⊢
  linarith [(abs_le.1 h).2]

end TrigBounds

end Englib
