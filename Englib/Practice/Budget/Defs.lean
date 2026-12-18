/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Budgets: mass, power, cost added up over a tree of subsystems: definitions

The definitions of `Englib.Practice.Budget` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.Budget

/-- A budget over `n` items. -/
structure Tree (n : Nat) where
  /-- The item each item belongs to, if any (`none` for a top item). -/
  parent : Fin n → Option (Fin n)
  /-- Own value of each item, not counting its sub-items. -/
  own : Fin n → Rat
  /-- Margin for what is not yet known, as a fraction of the own value (`1/5` = 20%). -/
  margin : Fin n → Rat
  /-- The most each item may use, if it has a limit. -/
  alloc : Fin n → Option Rat
  /-- The total of each item, as claimed by the producer (checked). -/
  total : Fin n → Rat

namespace Tree

variable {n : Nat} (b : Tree n)

/-- Own value with its margin. -/
def weight (i : Fin n) : Rat := b.own i * (1 + b.margin i)

/-- What a sub-item counts for in its parent's shares: its allocation if it has one, its total
otherwise. -/
def share (i : Fin n) : Rat := (b.alloc i).getD (b.total i)

/-- Adds `v j` to the slot of `j`'s parent, for each `j` of `l`. -/
def addToParents (v : Fin n → Rat) (l : List (Fin n)) (acc : Array Rat) : Array Rat :=
  l.foldl (fun acc j => match b.parent j with
    | some i => acc.modify i (· + v j)
    | none => acc) acc

/-- The sums over the sub-items of every item, in one pass. -/
def childSums (v : Fin n → Rat) : Array Rat :=
  b.addToParents v (List.finRange n) (Array.replicate n 0)

/-- The check of one item, given the sums over sub-items `cs` (totals) and `ss` (shares). -/
def itemOk (cs ss : Array Rat) (i : Fin n) : Bool :=
  (match b.parent i with | some p => decide (p < i) | none => true) &&
    decide (0 ≤ b.own i) && decide (0 ≤ b.margin i) &&
    decide (b.total i = b.weight i + cs.getD i 0) &&
    (match b.alloc i with
      | some a => decide (b.total i ≤ a) && decide (b.weight i + ss.getD i 0 ≤ a)
      | none => true)

/-- **The check in one pass**: the sums over sub-items are built once, then each item is
checked. -/
def check : Bool :=
  let cs := b.childSums b.total
  let ss := b.childSums b.share
  (List.finRange n).all (b.itemOk cs ss)

variable {b}

end Tree

end Englib.Budget

namespace Englib.Budget

namespace Tree

variable {n : Nat} (b : Tree n)

/-- The sum of `v` over the sub-items of `i`.
Over `Rat`, the model's `childSum` (`childSumQ_eq`). -/
def childSumQ (v : Fin n → Rat) (i : Fin n) : Rat :=
  (List.ofFn fun j => if b.parent j = some i then v j else 0).sum

/-- **Exact check.** Parents come first; own values and margins are not negative; each total
is the own value with margin plus the sub-items' totals; each total is within its allocation,
and so are the own value with margin and the sub-items' shares.
Over `Rat`, the model's `Check` (`CheckQ_eq`). -/
def CheckQ : Prop :=
  ∀ i, (∀ p, b.parent i = some p → p < i) ∧ 0 ≤ b.own i ∧ 0 ≤ b.margin i ∧
    b.total i = b.weight i + b.childSumQ b.total i ∧
    ∀ a, b.alloc i = some a → b.total i ≤ a ∧ b.weight i + b.childSumQ b.share i ≤ a

variable {b}

end Tree

end Englib.Budget
