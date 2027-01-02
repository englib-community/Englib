/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Redundant channels with proof tests: definitions

The definitions of `Englib.Core.Reliability.ProofTest` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib.ProofTest

/-- The binomial coefficient `n` choose `k`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- A group of `channels` equal channels of which `needed` must work. Rates are per hour and times
in hours. -/
structure Group where
  /-- Number of channels. -/
  channels : Nat
  /-- How many of them must work. -/
  needed : Nat
  /-- Rate of the dangerous failures that only the proof test reveals. -/
  undetected : Rat
  /-- Rate of the dangerous failures that diagnostics reveal at once. -/
  detected : Rat
  /-- Fraction of the undetected failures that strike all channels together. -/
  beta : Rat
  /-- The same fraction for the detected failures. -/
  betaDetected : Rat
  /-- Time between proof tests. -/
  interval : Rat
  /-- Time to repair a failure found by a proof test. -/
  repair : Rat
  /-- Time to restore a channel after its diagnostics report a failure. -/
  restore : Rat

/-- The number of failed channels at which the group fails. -/
def Group.fails (g : Group) : Nat := g.channels - g.needed + 1

/-- Rate of the undetected failures that strike one channel on its own. -/
def Group.own (g : Group) : Rat := (1 - g.beta) * g.undetected

/-- What repair and restoration add to the probability that one channel is down. -/
def Group.waiting (g : Group) : Rat :=
  g.own * g.repair + (1 - g.betaDetected) * g.detected * g.restore

/-- The average over `0 ≤ t ≤ T` of `(a t + b)^r`, with `x = a T`. -/
def averagePower (r : Nat) (x b : Rat) : Rat :=
  ((List.range (r + 1)).map fun k =>
    (binom r k : Rat) * x ^ k * b ^ (r - k) / ((k : Rat) + 1)).sum

/-- **Upper bound** on the average probability that the group is down: enough channels failed on
their own, or all struck together. -/
def Group.upper (g : Group) : Rat :=
  (binom g.channels g.fails : Rat) * averagePower g.fails (g.own * g.interval) g.waiting +
    (g.beta * g.undetected * (g.interval / 2 + g.repair) +
      g.betaDetected * g.detected * g.restore)

/-- Lower bound on the part due to channels failing on their own, undetected failures only. -/
def Group.lowerOwn (g : Group) : Rat :=
  let x := g.own * g.interval
  if x + g.waiting ≤ 1 then
    (binom g.channels g.fails : Rat) * (1 - (x + g.waiting)) ^ (g.channels - g.fails) *
      (x * (1 - x / 2)) ^ g.fails / ((g.fails : Rat) + 1)
  else 0

/-- Lower bound on the part due to failures striking all channels together. -/
def Group.lowerCommon (g : Group) : Rat :=
  let x := g.beta * g.undetected * g.interval
  if x ≤ 1 then x / 2 - x ^ 2 / 6 else 0

/-- The most the probability of a common failure can reach at any time. -/
def Group.commonMost (g : Group) : Rat :=
  g.beta * g.undetected * (g.interval + g.repair) + g.betaDetected * g.detected * g.restore

/-- **Lower bound** on the average probability that the group is down. -/
def Group.lower (g : Group) : Rat :=
  g.lowerOwn * (if g.commonMost ≤ 1 then 1 - g.commonMost else 0) + g.lowerCommon

/-- Whether the numbers of a group make sense. -/
def Group.ok (g : Group) : Bool :=
  decide (1 ≤ g.needed) && decide (g.needed ≤ g.channels) && decide (0 ≤ g.undetected) &&
    decide (0 ≤ g.detected) && decide (0 ≤ g.beta) && decide (g.beta ≤ 1) &&
    decide (0 ≤ g.betaDetected) && decide (g.betaDetected ≤ 1) && decide (0 < g.interval) &&
    decide (0 ≤ g.repair) && decide (0 ≤ g.restore)

/-- Upper bound for groups that are all needed. -/
def upperAll (gs : List Group) : Rat := (gs.map Group.upper).sum

/-- Lower bound for groups that are all needed: the largest of theirs. -/
def lowerAll (gs : List Group) : Rat := gs.foldl (fun m g => if m ≤ g.lower then g.lower else m) 0

end Englib.ProofTest
