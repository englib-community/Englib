/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Wind making structures vibrate (vortex shedding): definitions

The definitions of `Englib.FluidThermal.Fluid.VortexShedding` (see there for what they mean),
without its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401206`
-/

@[expose] public section

namespace Englib

namespace VortexShedding

/-- Shedding frequency (Hz): Strouhal number `St`, wind `U` (m/s), diameter `D` (m).
Over `Rat`, the model's `frequency` (`frequencyQ_eq`). -/
def frequencyQ (St U D : Rat) : Rat := St * U / D

/-- Critical wind speed (m/s) for a natural frequency `fn` (Hz).
Over `Rat`, the model's `criticalSpeed` (`criticalSpeedQ_eq`). -/
def criticalSpeedQ (fn D St : Rat) : Rat := fn * D / St

end VortexShedding

end Englib
