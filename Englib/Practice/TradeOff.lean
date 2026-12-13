/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Practice.Pareto
public import Mathlib.Data.List.FinRange

/-!
# Trade-offs: is the chosen option beaten on every point?

Several options are scored on the same criteria (cost, mass, risk), lower being better. An
option is *beaten* when another is at least as good on every criterion and better on one
(`Pareto.Dominates`). A chosen option that is beaten should not be chosen, unless a criterion is
missing from the list.

## Main definitions

* `TradeOff.Check`: for each other option, the chosen one is better on some criterion (given
  as a witness), or the two are equal on every criterion.

## Main statements

* `TradeOff.not_beaten`: **no option beats the chosen one.**

## Implementation notes

One look-up per option and criterion. A criterion where higher is better (range, life) is
turned into lower-is-better by changing its sign.

## Tags

trade-off, Pareto, decision, systems engineering

## Summary

- Contents: trade-offs between options
- Results: **no option beats the chosen one on every point**

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.TradeOff

variable {m k : ℕ}

/-- **The exact check.** For each option `o`: when `wit o = some j`, the chosen option `c` is
better than `o` on criterion `j`; when `wit o = none`, `o` equals `c` on every criterion. -/
def Check (v : Fin m → Fin k → ℚ) (c : Fin m) (wit : Fin m → Option (Fin k)) : Prop :=
  ∀ o ∈ List.finRange m, (∀ j ∈ wit o, v c j < v o j) ∧
    (wit o = none → ∀ j ∈ List.finRange k, v o j = v c j)

/-- The check, decided by plain loops (fast on long lists). -/
instance (v : Fin m → Fin k → ℚ) (c : Fin m) (wit : Fin m → Option (Fin k)) :
    Decidable (Check v c wit) :=
  decidable_of_iff ((List.finRange m).all (fun o =>
      (match wit o with
        | some j => decide (v c j < v o j)
        | none => (List.finRange k).all fun j => decide (v o j = v c j))) = true)
    (by
      simp only [Check, List.all_eq_true]
      refine forall₂_congr fun o _ => ?_
      cases wit o <;> simp)

/-- **No option beats the chosen one**: none is as good on every criterion and better on
one. -/
theorem not_beaten {v : Fin m → Fin k → ℚ} {c : Fin m} {wit : Fin m → Option (Fin k)}
    (h : Check v c wit) (o : Fin m) : ¬ Pareto.Dominates (v o) (v c) := by
  rintro ⟨hle, j, hj⟩
  have ho := h o (List.mem_finRange o)
  cases hw : wit o with
  | some i => exact absurd (hle i) (not_le.2 (ho.1 i hw))
  | none =>
    rw [ho.2 hw j (List.mem_finRange j)] at hj
    exact lt_irrefl _ hj

end Englib.TradeOff
