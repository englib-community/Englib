/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Heat lost by radiation: definitions

The definitions of `Englib.FluidThermal.Heat.Radiation` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401299`
-/

@[expose] public section

namespace Englib

namespace Radiation

/-- Stefan–Boltzmann constant, W/(m² K⁴), rounded (CODATA 2018). Deprecated: it is **below** the
exact `σ` (`Constants.codata_lt_stefanBoltzmann`), so an upper bound computed with it can be too
low. Use `Constants.stefanBoltzmann` with `Constants.stefanLo` or `Constants.stefanHi`. -/
@[deprecated "use Constants.stefanBoltzmann and its bounds" (since := "2026-12-14")]
def stefanBoltzmann : Rat := 5670374419 / 10 ^ 17

/-- Net heat lost by radiation (W). Over `Rat`, the model's `net` (`netQ_eq`). -/
def netQ (ε σ A T₁ T₂ : Rat) : Rat := ε * σ * A * (T₁ ^ 4 - T₂ ^ 4)

end Radiation

end Englib
