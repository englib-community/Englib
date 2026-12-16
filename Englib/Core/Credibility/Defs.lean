/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Maturity of a simulation effort: PCMM and the NASA-STD-7009B assessment levels: definitions

The definitions of `Englib.Core.Credibility` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Credibility

/-- Highest maturity level: `3` (Oberkampf and Roy 2010, Table 15.1). -/
def maxLevel : Rat := 3

/-- A score is on the scale: between `0` and `3`, a whole number of tenths (Section 15.2.2). -/
def InScale (s : Rat) : Prop := 0 ≤ s ∧ s ≤ maxLevel ∧ (s * 10).den = 1

instance (s : Rat) : Decidable (InScale s) := by unfold InScale; infer_instance

/-- The colours of Table 15.4. -/
inductive Colour where
  /-- The assessment meets or exceeds the requirement. -/
  | green
  /-- Short by one level or less. -/
  | yellow
  /-- Short by two levels or less. -/
  | pink
  /-- Short by three levels or less. -/
  | red
  deriving DecidableEq, Repr

/-- The colour of an element from its assessed and required scores (Table 15.4). -/
def colour (assessed required : Rat) : Colour :=
  if required ≤ assessed then .green
  else if required - assessed ≤ 1 then .yellow
  else if required - assessed ≤ 2 then .pink
  else .red

/-- The aggregation triple `[min, mean, max]` of nonempty scores (Eq. (15.1)). -/
def triple (s : List Rat) : Rat × Rat × Rat :=
  (s.foldr min (s.headD 0), s.sum / s.length, s.foldr max (s.headD 0))

/-- Highest level of the illustrative labelling of NASA-STD-7009B, Appendix E.2: `4`
("gold-standard" evidence; `0` is "no supporting information"). A project may relabel. -/
def nasaMaxLevel : Nat := 4

/-- The gap of a factor: how many levels the assessed level falls short of the threshold, `0`
when it reaches it (NASA-STD-7009B, 4.3.8: the outcome includes "the gaps between the assessed
levels and the thresholds"). -/
def nasaGap (assessed threshold : Nat) : Nat := threshold - assessed

end Credibility

end Englib
