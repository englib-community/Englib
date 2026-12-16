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

/-- Vapour in equilibrium with the liquid `x`: relative volatility `α`.
Over `Rat`, the model's `vapour` (`vapourQ_eq`). -/
def vapourQ (α x : Rat) : Rat := α * x / (1 + (α - 1) * x)

/-- Liquid in equilibrium with the vapour `y`. Over `Rat`, the model's `liquid` (`liquidQ_eq`). -/
def liquidQ (α y : Rat) : Rat := y / (α - (α - 1) * y)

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

namespace Data

end Data

end Field

section Order

end Order

/-- Column to check. -/
structure Column where
  /-- Data. -/
  data : Data Rat
  /-- Number of ideal stages. -/
  stages : Nat

namespace Column

variable (c : Column)

variable {c}

end Column

end Distillation

end Englib
