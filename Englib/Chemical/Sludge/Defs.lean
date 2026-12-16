/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Activated sludge: definitions

The definitions of `Englib.Chemical.Sludge` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400410`
-/

@[expose] public section

namespace Englib

namespace Sludge

/-- Sludge age (days): tank `V` (m³), biomass `X` (kg/m³), waste flow `Qw` (m³/day) at `Xw`
(kg/m³). Over `Rat`, the model's `sludgeAge` (`sludgeAgeQ_eq`). -/
def sludgeAgeQ (V X Qw Xw : Rat) : Rat := V * X / (Qw * Xw)

/-- Food-to-microorganism ratio (1/day): flow `Q` (m³/day), pollution `S₀` (kg/m³).
Over `Rat`, the model's `foodToMass` (`foodToMassQ_eq`). -/
def foodToMassQ (Q S₀ V X : Rat) : Rat := Q * S₀ / (V * X)

/-- Waste flow (m³/day) for a sludge age `θ`.
Over `Rat`, the model's `wasteFlow` (`wasteFlowQ_eq`). -/
def wasteFlowQ (V X θ Xw : Rat) : Rat := V * X / (θ * Xw)

end Sludge

end Englib
