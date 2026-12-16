/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Biomedical.Mechanostat.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Bone adaptation (Frost's mechanostat)

Bone senses its strain `ε = σ / E`. Below a threshold `lo` it is lost (disuse), between `lo` and
`hi` it is kept, above `hi` it is added. The thresholds are inputs: they vary between bones and
studies.

## Main definitions

* `Mechanostat.strain`, `Mechanostat.zone` (0 disuse, 1 adapted, 2 overload).

## Main statements

* `Mechanostat.zone_mono`: **more strain never gives a lower zone**.
* `Mechanostat.strain_mono`: more stress, more strain.

## Implementation notes

A qualitative model: it tells the direction of the change, not its speed.

## Tags

mechanobiology, bone remodelling, mechanostat, strain

## Summary

- Contents: bone adapting to its strain (mechanostat)
- Results: **more strain never moves bone to a lower zone**

## Field

ANZSRC 2020 `400307`
-/

@[expose] public section

namespace Englib

namespace Mechanostat

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Strain from the stress `σ` and the modulus `E`. -/
def strain (σ E : K) : K := σ / E

/-- The checker's `strainQ` (over `ℚ`, in `Defs`) is `strain`. -/
theorem strainQ_eq (σ E : ℚ) :
    strainQ σ E = strain σ E := rfl

/-- More stress, more strain. -/
theorem strain_mono {σ σ' E : K} (hE : 0 < E) (h : σ ≤ σ') : strain σ E ≤ strain σ' E :=
  div_le_div_of_nonneg_right h hE.le

/-- Zone of the strain `ε`: 0 below `lo` (bone lost), 1 up to `hi` (kept), 2 above (added). -/
def zone (lo hi ε : K) : ℕ := if ε < lo then 0 else if ε ≤ hi then 1 else 2

/-- The checker's `zoneQ` (over `ℚ`, in `Defs`) is `zone`. -/
theorem zoneQ_eq (lo hi ε : ℚ) :
    zoneQ lo hi ε = zone lo hi ε := rfl

/-- **More strain never gives a lower zone.** -/
theorem zone_mono {lo hi ε ε' : K} (h : ε ≤ ε') : zone lo hi ε ≤ zone lo hi ε' := by
  unfold zone
  split_ifs <;> first | omega | (exfalso; linarith)

end Mechanostat

end Englib
