/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Earthquake force from a response spectrum

A structure with one degree of freedom (mass `m`, stiffness `k`) shaken by an earthquake.

## Main definitions

* `Spectrum.force`: equivalent static force `m Sa`.
* `Spectrum.pseudoAcc`: `ω² Sd` with `ω² = k / m`.

## Main statements

* `Spectrum.force_eq`: **`m Sa = k Sd`**: the spring force at the largest displacement.
* `Spectrum.force_le`: a higher spectrum gives a higher force.

## Implementation notes

Linear elastic structure with one mode. The spectrum values come from the design code of the
country, which Englib does not transcribe.

## Tags

response spectrum, structural dynamics, earthquake

## Summary

- Contents: earthquake force on a simple structure
- Results: mass times spectral acceleration equals stiffness times spectral displacement

## Field

ANZSRC 2020 `400509`
-/

@[expose] public section

namespace Englib

namespace Spectrum

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Equivalent static force (N): mass `m` (kg), spectral acceleration `Sa` (m/s²). -/
def force (m Sa : K) : K := m * Sa

/-- Pseudo-acceleration (m/s²) from the spectral displacement `Sd` (m). -/
def pseudoAcc (k m Sd : K) : K := k / m * Sd

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **`m Sa = k Sd`.** -/
theorem force_eq {k m Sd : K} (hm : m ≠ 0) : force m (pseudoAcc k m Sd) = k * Sd := by
  unfold force pseudoAcc
  field_simp

/-- A higher spectrum gives a higher force. -/
theorem force_le {m Sa Sa' : K} (hm : 0 ≤ m) (h : Sa ≤ Sa') : force m Sa ≤ force m Sa' :=
  mul_le_mul_of_nonneg_left h hm

end Spectrum

end Englib
