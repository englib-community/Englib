/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Validity

/-!
# Thin cylindrical pressure vessel: definitions

The definitions of `Englib.Mechanical.Pressure.ThinVessel` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401707`
-/

@[expose] public section

namespace Englib

namespace Pressure

/-- A cylinder under internal pressure. -/
structure Vessel where
  /-- Pressure. -/
  p : Rat
  /-- Mean radius. -/
  r : Rat
  /-- Thickness. -/
  t : Rat

namespace Vessel

variable (v : Vessel)

/-- Hoop stress. -/
def hoop : Rat := v.p * v.r / v.t

/-- Axial stress of a closed cylinder. -/
def axial : Rat := v.p * v.r / (2 * v.t)

/-- Range of the thin theory: radius at least `ratio` thicknesses. -/
def Thin (ratio : Rat) : Prop := 0 < v.t ∧ ratio * v.t ≤ v.r

/-- Within the range, the hoop stress is at most `allow`. -/
def Check (ratio allow : Rat) : Prop := v.Thin ratio ∧ 0 ≤ v.p ∧ 0 ≤ v.r ∧ v.p * v.r ≤ allow * v.t

instance (ratio allow : Rat) : Decidable (v.Check ratio allow) := by
  unfold Check Thin; infer_instance

end Vessel

end Pressure

end Englib
