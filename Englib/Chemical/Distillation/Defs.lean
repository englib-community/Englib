/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Distillation columns: definitions

The definitions of `Englib.Chemical.Distillation` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400409`
-/

@[expose] public section

namespace Englib

namespace Distillation

section Field

/-- Data: volatility `α`, reflux `R`, feed `z`, products `top` and `bottom`, share `d` of the feed
that leaves at the top, last stage above the feed `f`. -/
structure Data (K : Type) where
  /-- Relative volatility. -/
  α : K
  /-- Reflux ratio. -/
  reflux : K
  /-- Feed. -/
  feed : K
  /-- Top product. -/
  top : K
  /-- Share of the feed that leaves at the top. -/
  share : K
  /-- Number of stages above the feed. -/
  above : Nat

end Field

/-- Column to check. -/
structure Column where
  /-- Data. -/
  data : Data Rat
  /-- Number of ideal stages. -/
  stages : Nat

end Distillation

end Englib

namespace Englib

namespace Distillation

section Field

/-- Vapour in equilibrium with the liquid `x`: relative volatility `α`.
Over `Rat`, the model's `vapour` (`vapourQ_eq`). -/
def vapourQ (α x : Rat) : Rat := α * x / (1 + (α - 1) * x)

/-- Liquid in equilibrium with the vapour `y`. Over `Rat`, the model's `liquid` (`liquidQ_eq`). -/
def liquidQ (α y : Rat) : Rat := y / (α - (α - 1) * y)

namespace Data

variable (c : Data Rat)

/-- Bottom product, by balance: `feed = share top + (1 - share) bottom`.
Over `Rat`, the model's `bottom` (`bottomQ_eq`). -/
def bottomQ : Rat := (c.feed - c.share * c.top) / (1 - c.share)

/-- Vapour that rises from the next stage, by balance.
Over `Rat`, the model's `line` (`lineQ_eq`). -/
def lineQ (k : Nat) (x : Rat) : Rat :=
  if k < c.above then (c.reflux * x + c.top) / (c.reflux + 1)
  else ((c.reflux * c.share + 1) * x - (1 - c.share) * c.bottomQ) / ((c.reflux + 1) * c.share)

/-- Liquid leaving each stage (0 is the top), step by step.
Over `Rat`, the model's `steps` (`stepsQ_eq`). -/
def stepsQ : Nat → Rat
  | 0 => liquidQ c.α c.top
  | k + 1 => liquidQ c.α (c.lineQ k (stepsQ k))

end Data

end Field

namespace Column

variable (c : Column)

/-- The inputs are in their meaning. Over `Rat`, the model's `Sound` (`SoundQ_eq`). -/
def SoundQ : Prop :=
  1 < c.data.α ∧ 0 < c.data.reflux ∧ 0 < c.data.share ∧ c.data.share < 1 ∧
    0 ≤ c.data.bottomQ ∧ c.data.bottomQ < c.data.feed ∧ c.data.feed < c.data.top ∧
    c.data.top < 1 ∧ c.data.above < c.stages

instance decidableSoundQ : Decidable c.SoundQ := by unfold SoundQ; infer_instance

/-- Every stage has less of the light part than the one above, and no amount is negative. With too
little reflux this fails: the column cannot work.
Over `Rat`, the model's `Possible` (`PossibleQ_eq`). -/
def PossibleQ : Prop :=
  (∀ k < c.stages - 1, c.data.stepsQ (k + 1) < c.data.stepsQ k) ∧ 0 ≤ c.data.stepsQ (c.stages - 1)

instance decidablePossibleQ : Decidable c.PossibleQ := by unfold PossibleQ; infer_instance

/-- **Exact check**: the stages are possible, and the last one is at most as rich as the bottom
product. Over `Rat`, the model's `Check` (`CheckQ_eq`). -/
def CheckQ : Prop := c.SoundQ ∧ c.PossibleQ ∧ c.data.stepsQ (c.stages - 1) ≤ c.data.bottomQ

instance decidableCheckQ : Decidable c.CheckQ := by unfold CheckQ; infer_instance

variable {c}

end Column

end Distillation

end Englib
