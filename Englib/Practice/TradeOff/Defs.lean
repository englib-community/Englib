/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Trade-offs: is the chosen option beaten on every point?: definitions

The definitions of `Englib.Practice.TradeOff` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.TradeOff

variable {m k : Nat}

/-- **The exact check.** For each option `o`: when `wit o = some j`, the chosen option `c` is
better than `o` on criterion `j`; when `wit o = none`, `o` equals `c` on every criterion. -/
def Check (v : Fin m → Fin k → Rat) (c : Fin m) (wit : Fin m → Option (Fin k)) : Prop :=
  ∀ o ∈ List.finRange m, (∀ j ∈ wit o, v c j < v o j) ∧
    (wit o = none → ∀ j ∈ List.finRange k, v o j = v c j)

/-- The check, decided by plain loops (fast on long lists). -/
instance (v : Fin m → Fin k → Rat) (c : Fin m) (wit : Fin m → Option (Fin k)) :
    Decidable (Check v c wit) :=
  decidable_of_iff ((List.finRange m).all (fun o =>
      (match wit o with
        | some j => decide (v c j < v o j)
        | none => (List.finRange k).all fun j => decide (v o j = v c j))) = true)
    (by
      simp only [Check, List.all_eq_true]
      refine forall₂_congr fun o _ => ?_
      cases wit o <;> simp)

end Englib.TradeOff
