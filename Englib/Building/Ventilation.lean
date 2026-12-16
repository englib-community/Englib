/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Building.Ventilation.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Ventilation

A room of volume `V` (m³) needs `n` air changes per hour, and `q` (m³/h) for each of `p` people.
The flow `Q` (m³/h) must meet both. The rates come from the rule or guide followed.

## Main definitions

* `Ventilation.required`: `max (n V) (q p)`.
* `Ventilation.ach`: air changes per hour `Q / V`.

## Main statements

* `Ventilation.ok_iff`: **`Q` meets the requirement exactly when `n V ≤ Q` and `q p ≤ Q`**.
* `Ventilation.ach_iff`: at least `n` air changes exactly when `n V ≤ Q`.

## Implementation notes

Perfect mixing of the air in the room.

## Tags

ventilation, air changes, indoor air

## Summary

- Contents: ventilation rate of a room
- Results: **a fresh air flow meets both the air change and the per-person rate exactly when it
  meets each**

## Field

ANZSRC 2020 `330206`
-/

@[expose] public section

namespace Englib

namespace Ventilation

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Required flow `max (n V) (q p)` (m³/h). -/
def required (n V q p : K) : K := max (n * V) (q * p)

/-- The checker's `requiredQ` (over `ℚ`, in `Defs`) is `required`. -/
theorem requiredQ_eq (n V q p : ℚ) :
    requiredQ n V q p = required n V q p := rfl

/-- Air changes per hour `Q / V`. -/
def ach (Q V : K) : K := Q / V

/-- The checker's `achQ` (over `ℚ`, in `Defs`) is `ach`. -/
theorem achQ_eq (Q V : ℚ) :
    achQ Q V = ach Q V := rfl

omit [IsStrictOrderedRing K] in
/-- **`Q` meets the requirement exactly when it meets each part.** -/
theorem ok_iff {n V q p Q : K} : required n V q p ≤ Q ↔ n * V ≤ Q ∧ q * p ≤ Q :=
  max_le_iff

/-- At least `n` air changes exactly when `n V ≤ Q`. -/
theorem ach_iff {n V Q : K} (hV : 0 < V) : n ≤ ach Q V ↔ n * V ≤ Q := by
  unfold ach
  rw [le_div_iff₀ hV]

end Ventilation

end Englib
