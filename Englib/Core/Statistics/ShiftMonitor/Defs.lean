/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.RankTree.Defs

/-!
# Shift monitor: the betting rule, as the checker computes it

The rule `restarting-ranks-v1` of `Englib.Core.Statistics.ShiftMonitor` (see there for what it
means and what is proved), without its theorems, so that the checker runs it without Mathlib.

Money is counted in whole units, `unit` of them being the starting wealth of 1, and every
payout is rounded down. The rounding is part of the rule: it can only lose money, so it cannot
cause false alarms.
-/

@[expose] public section

universe u

namespace Englib

namespace ShiftMonitor

/-- A bet's size is a whole number of these parts of the stake: `betParts` parts are the
whole. -/
def betParts : Nat := 4

/-- A constant bet on the rank of the next item: that it is high (`up`) or low, with
`size / betParts` of the stake at risk. -/
structure RankBet where
  /-- Whether the bet is that the new score is high among those seen. -/
  up : Bool
  /-- The part of the stake at risk, in `betParts`-ths. -/
  size : Nat

/-- The bets of the rule `restarting-ranks-v1`: up and down, with all, half and a quarter of the
stake at risk. A large bet finds a large shift fast, a small one finds a small shift at all. -/
def bets : List RankBet :=
  [⟨true, 4⟩, ⟨false, 4⟩, ⟨true, 2⟩, ⟨false, 2⟩, ⟨true, 1⟩, ⟨false, 1⟩]

/-- What a stake of `c` units becomes when the new item is number `t` (from 1) and `r` of the
`t − 1` earlier ones are below it, rounded down. With `q` the share `(2 r + 1) / t` between 0
and 2 (for a bet that the item is low, counting those above it), and `h = size / betParts`, the
stake is multiplied by `1 − h + h q`. Over the `t` ranks, equally likely when nothing changed,
the average of this factor is 1: the bet is fair. -/
def RankBet.payout (b : RankBet) (t r c : Nat) : Nat :=
  c * ((betParts - b.size) * t + b.size * (2 * (if b.up then r else t - 1 - r) + 1)) /
    (betParts * t)

/-- The starting wealth of 1, in units of money: `2¹⁰⁰`, so that the rounding does not show. -/
def unit : Nat := 2 ^ 100

/-- What each bet receives from the reserve at monitored item `s` (from 1), in units:
`1 / (2ᵏ (k + 1) (k + 2))` of the starting wealth shared among the bets, with `k = ⌊log₂ s⌋`.
The items `2ᵏ, …, 2ᵏ⁺¹ − 1` share `1 / ((k + 1) (k + 2))`, and these add up to 1 over all `k`:
the reserve is never exhausted, so there is always fresh money for a shift that starts late. -/
def freshStake (s : Nat) : Nat :=
  let k := Nat.log2 s
  unit / (bets.length * 2 ^ k * ((k + 1) * (k + 2)))

/-- The state of the monitor. -/
structure State where
  /-- How many items were seen, the reference ones included. -/
  items : Nat
  /-- The reserve: money not yet bet, in units. -/
  reserve : Nat
  /-- The money on each bet, in units. -/
  stakes : List Nat

/-- The monitor before the first item: all the money in the reserve. -/
def start : State := ⟨0, unit, List.replicate bets.length 0⟩

/-- The total money, in units. -/
def State.wealth (m : State) : Nat := m.reserve + m.stakes.sum

/-- One item, with `r` earlier items below it. A reference item (one of the first `reference`)
is only counted. For a monitored one, each bet first receives its fresh stake from the reserve,
then pays according to the rank. The stakes are fixed by the ranks of the earlier items: the
rank `r` enters only in the payout. -/
def State.step (reference : Nat) (m : State) (r : Nat) : State :=
  let t := m.items + 1
  if t ≤ reference then { m with items := t }
  else
    let a := min (freshStake (t - reference)) (m.reserve / bets.length)
    ⟨t, m.reserve - bets.length * a, List.zipWith (fun b c => b.payout t r (c + a)) bets m.stakes⟩

/-- The state after items with these ranks (each among the earlier ones, from 0). -/
def stateAfter (reference : Nat) (ranks : List Nat) : State :=
  ranks.foldl (State.step reference) start

/-- The wealth, in units, after items with these ranks. -/
def wealthAfter (reference : Nat) (ranks : List Nat) : Nat := (stateAfter reference ranks).wealth

/-- The wealth in units at which the alarm is raised for a false-alarm rate `α`: `1 / α` times
the starting wealth, rounded up. -/
def alarmLevel (α : Rat) : Nat := ((unit : Rat) / α).ceil.toNat

/-- What the monitor says of a log. -/
inductive Outcome where
  /-- The alarm was raised at the item that brought the number of items to `state.items`. -/
  | alarm (state : State)
  /-- The log ended without an alarm. -/
  | quiet (state : State)
  /-- The item after the first `items` ones equals an earlier one: it has no rank. -/
  | tie (items : Nat)

/-- An item of the log: its score, and a number that orders items with equal scores. -/
abbrev Item := Rat × Nat

/-- The order of the items: by score, and by the second number when the scores are equal. -/
def Item.lt (a b : Item) : Bool :=
  decide (a.1 < b.1) || (decide (a.1 = b.1) && decide (a.2 < b.2))

/-- Go through the items, ranking each among the earlier ones (held by the tree), until the
wealth reaches the level or the log ends. -/
def runFrom {α : Type u} (lt : α → α → Bool) (reference level : Nat) :
    List α → RankTree α → State → Outcome
  | [], _, m => .quiet m
  | x :: xs, T, m =>
    match T.rank? lt x with
    | none => .tie m.items
    | some r =>
      let m' := m.step reference r
      if level ≤ m'.wealth then .alarm m'
      else runFrom lt reference level xs (T.insert lt x) m'

/-- Run the monitor on a whole log. -/
def run (reference level : Nat) (log : List Item) : Outcome :=
  runFrom Item.lt reference level log .nil start

end ShiftMonitor

end Englib
