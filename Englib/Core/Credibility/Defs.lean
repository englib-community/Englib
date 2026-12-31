/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

/-!
# Maturity of a simulation effort: PCMM, NASA-STD-7009B, risk-informed credibility: definitions

The definitions of `Englib.Core.Credibility` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Credibility

/-- Highest maturity level: `3` (SAND2007-5948, Table 1). -/
def maxLevel : Rat := 3

/-- A score is on the scale: between `0` and `3`, a whole number of tenths (SAND2007-5948,
Section 4.1). -/
def InScale (s : Rat) : Prop := 0 ≤ s ∧ s ≤ maxLevel ∧ (s * 10).den = 1

instance (s : Rat) : Decidable (InScale s) := by unfold InScale; infer_instance

/-- The colours of SAND2007-5948, Section 5.1. -/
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

/-- The colour of an element from its assessed and required scores (SAND2007-5948, Section 5.1). -/
def colour (assessed required : Rat) : Colour :=
  if required ≤ assessed then .green
  else if required - assessed ≤ 1 then .yellow
  else if required - assessed ≤ 2 then .pink
  else .red

/-- The aggregation triple `[min, mean, max]` of nonempty scores (SAND2007-5948, Eq. (1)). -/
def triple (s : List Rat) : Rat × Rat × Rat :=
  (s.foldr min (s.headD 0), s.sum / s.length, s.foldr max (s.headD 0))

/-- Highest level of the illustrative labelling of NASA-STD-7009B, Appendix E.2: `4`
("gold-standard" evidence; `0` is "no supporting information"). A project may relabel. -/
def nasaMaxLevel : Nat := 4

/-- The gap of a factor: how many levels the assessed level falls short of the threshold, `0`
when it reaches it (NASA-STD-7009B, 4.3.8: the outcome includes "the gaps between the assessed
levels and the thresholds"). -/
def nasaGap (assessed threshold : Nat) : Nat := threshold - assessed

/-- The model risk of the FDA guidance *Assessing the Credibility of Computational Modeling and
Simulation in Medical Device Submissions* (17 November 2023, Section VI.A.(3), Figure 2, after
ASME V&V 40), on a 3 × 3 grid: model influence and decision consequence each `0` (low), `1`
(medium) or `2` (high); the risk is their sum, `0` (low), `1` (low-medium), `2` (medium), `3`
(medium-high) or `4` (high). Transcribed from the figure, not reviewed; the guidance calls it a
possible scheme and allows others (a project may give its own grid). -/
def fda2023Risk (influence consequence : Nat) : Nat := influence + consequence

/-- The grid of Figure 2 of the FDA 2023 guidance, rows influence, columns consequence. -/
def fda2023Grid : List (List Nat) :=
  (List.range 3).map fun i => (List.range 3).map fun j => fda2023Risk i j

/-- The names of the levels of a 3 × 3 grid: low, medium, high. -/
def gradeName : Nat → String
  | 0 => "low"
  | 1 => "medium"
  | _ => "high"

/-- The names of the five model risk levels of the FDA 2023 guidance, Figure 2. -/
def riskName : Nat → String
  | 0 => "low"
  | 1 => "low-medium"
  | 2 => "medium"
  | 3 => "medium-high"
  | _ => "high"

/-- A model risk grid (rows: influence, columns: consequence, levels `0` to `4`) is monotone:
more influence or a worse consequence never lowers the risk. -/
def GridMonotone (g : List (List Nat)) : Prop :=
  g.length = 3 ∧ (∀ r ∈ g, r.length = 3 ∧ ∀ x ∈ r, x ≤ 4) ∧
    (∀ i j i' j' : Fin 3, i ≤ i' → j ≤ j' →
      (g.getD i []).getD j 0 ≤ (g.getD i' []).getD j' 0)

instance (g : List (List Nat)) : Decidable (GridMonotone g) := by
  unfold GridMonotone; infer_instance

/-- A credibility factor of a risk-informed assessment (FDA 2023 guidance, Step 5): its gradation
has `levels` levels, `1` to `levels`; the project states the level commensurate with model risk,
and a prospective goal, an assessed level, or both. -/
structure Factor where
  /-- Number of levels of the gradation. -/
  levels : Nat
  /-- The level commensurate with model risk. -/
  commensurate : Nat
  /-- The credibility goal, for prospectively planned activities. -/
  goal : Option Nat
  /-- The assessed level, for performed activities. -/
  assessed : Option Nat
  /-- Whether a rationale (or a justification) is given. -/
  rationale : Bool

/-- A factor passes (FDA 2023 guidance, Step 5.3): its levels are on its gradation, a goal or an
assessed level below the commensurate level comes with a rationale, and an assessed level
reaches the goal. -/
def FactorOk (f : Factor) : Prop :=
  1 ≤ f.commensurate ∧ f.commensurate ≤ f.levels ∧ (f.goal.isSome || f.assessed.isSome) ∧
    (∀ g ∈ f.goal.toList, 1 ≤ g ∧ g ≤ f.levels ∧ (g < f.commensurate → f.rationale)) ∧
    (∀ a ∈ f.assessed.toList, 1 ≤ a ∧ a ≤ f.levels ∧ (a < f.commensurate → f.rationale) ∧
      ∀ g ∈ f.goal.toList, g ≤ a)

instance (f : Factor) : Decidable (FactorOk f) := by unfold FactorOk; infer_instance

end Credibility

end Englib
