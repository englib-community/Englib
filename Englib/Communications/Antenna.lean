/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Communications.Antenna.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Antenna size and radiated power

## Main definitions

* `Antenna.dipole`: length of a half-wave dipole, `k c / (2 f)`, with a shortening factor `k`.
* `Antenna.eirp`: radiated power in dBm, `P + G - L`.
* `Antenna.farField`: start of the far field, `2 D² / λ`.

## Main statements

* `Antenna.dipole_double`: twice the frequency, half the length.
* `Antenna.eirp_le_iff`: **within a legal limit exactly when the transmitter power is at most
  `limit - G + L`**.

## Implementation notes

The legal limits are national data (Englib keeps the country as a parameter elsewhere).

## Tags

dipole, EIRP, far field, antennas

## Summary

- Contents: antenna size and radiated power
- Results: twice the frequency, half the dipole; **EIRP adds in decibels**

## Field

ANZSRC 2020 `400601`
-/

@[expose] public section

namespace Englib

namespace Antenna

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Half-wave dipole length (m): shortening factor `k`, speed of light `c` (m/s), frequency `f`
(Hz). -/
def dipole (k c f : K) : K := k * c / (2 * f)

/-- The checker's `dipoleQ` (over `ℚ`, in `Defs`) is `dipole`. -/
theorem dipoleQ_eq (k c f : ℚ) :
    dipoleQ k c f = dipole k c f := rfl

/-- Radiated power (dBm): transmitter `P` (dBm), antenna gain `G` (dBi), cable loss `L` (dB). -/
def eirp (P G L : K) : K := P + G - L

/-- The checker's `eirpQ` (over `ℚ`, in `Defs`) is `eirp`. -/
theorem eirpQ_eq (P G L : ℚ) :
    eirpQ P G L = eirp P G L := rfl

/-- Start of the far field (m): antenna size `D` (m), wavelength `w` (m). -/
def farField (D w : K) : K := 2 * D ^ 2 / w

/-- The checker's `farFieldQ` (over `ℚ`, in `Defs`) is `farField`. -/
theorem farFieldQ_eq (D w : ℚ) :
    farFieldQ D w = farField D w := rfl

/-- Twice the frequency, half the length. -/
theorem dipole_double (k c f : K) : dipole k c (2 * f) = dipole k c f / 2 := by
  unfold dipole
  ring

/-- **Within the limit exactly when the transmitter power is at most `limit - G + L`.** -/
theorem eirp_le_iff {P G L limit : K} : eirp P G L ≤ limit ↔ P ≤ limit - G + L := by
  unfold eirp
  constructor <;> intro h <;> linarith

end Antenna

end Englib
