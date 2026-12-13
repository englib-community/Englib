/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Ideal gases (NASA Glenn coefficients)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.

The data are checked against the table of values at 298.15 K printed in NASA TP-2002-211556
(McBride, Zehe and Gordon, 2002, Table B1, "Thermodynamic properties for gases at 0 and
298.15 K"): heat capacity and entropy in J/(mol·K) and enthalpy of formation in kJ/mol, all
printed with 3 decimals, so each value must agree within half a unit of the last digit.
-/

open Englib

namespace Englib.Tests

/-- The reference temperature of the report's table, K. -/
def tRef : ℚ := 29815 / 100

/-- Half a unit of the third decimal. -/
def halfMilli : ℚ := 1 / 2000

/-- The gas's first range of coefficients agrees with the report's table: heat capacity `cp`
and entropy `s` (J/(mol·K)), enthalpy `h` (kJ/mol), each within half a unit of the last
printed digit. -/
def agrees (g : Gas.Species) (cp s h : ℚ) : Bool :=
  match g.piece tRef with
  | none => false
  | some c =>
    decide (|c.cpRQ tRef * Gas.R - cp| ≤ halfMilli) &&
    decide (s - halfMilli ≤ c.sRLo tRef * Gas.R ∧ c.sRHi tRef * Gas.R ≤ s + halfMilli) &&
    decide (h * 1000 - 1000 * halfMilli ≤ c.hRLo tRef * Gas.R ∧
      c.hRHi tRef * Gas.R ≤ h * 1000 + 1000 * halfMilli)

/- The values printed in the report's table at 298.15 K. -/
#guard agrees Gas.nitrogen 29.124 191.610 0
#guard agrees Gas.oxygen 29.378 205.149 0
#guard agrees Gas.argon 20.786 154.847 0
#guard agrees Gas.carbonDioxide 37.135 213.787 (-393.510)
#guard agrees Gas.water 33.588 188.829 (-241.826)
#guard agrees Gas.carbonMonoxide 29.141 197.660 (-110.535)
#guard agrees Gas.hydrogen 28.836 130.681 0
#guard agrees Gas.methane 35.691 186.371 (-74.600)

/-- A wrong value is caught. -/
example : agrees Gas.nitrogen 29.130 191.610 0 = false := by decide +kernel

/-- 10 mol/s of dry air (N₂ 78.09%, O₂ 20.95%, Ar 0.96%) heated from 300 K to 1200 K. -/
def airHeating (heat tol : String) : String :=
  "{\"kind\": \"gas-heating\", \"composition\": [" ++
  "{\"gas\": \"N2\", \"fraction\": {\"num\": 7809, \"den\": 10000}}, " ++
  "{\"gas\": \"O2\", \"fraction\": {\"num\": 2095, \"den\": 10000}}, " ++
  "{\"gas\": \"Ar\", \"fraction\": {\"num\": 96, \"den\": 10000}}], " ++
  "\"flow\": {\"num\": 10, \"den\": 1}, \"t1\": {\"num\": 300, \"den\": 1}, " ++
  "\"t2\": {\"num\": 1200, \"den\": 1}, \"heat\": " ++ heat ++ ", \"tolerance\": " ++ tol ++ "}"

/- About 283.13 kW: claimed within 1 W, accepted; a constant heat capacity of 29.1 J/(mol·K)
gives 261.9 kW, refused. -/
#guard (Cert.verifyGasHeatingJson
  (airHeating "{\"num\": 283131, \"den\": 1}" "{\"num\": 1, \"den\": 1}")).toBool
#guard Cert.verifyGasHeatingJson
  (airHeating "{\"num\": 261900, \"den\": 1}" "{\"num\": 1, \"den\": 1}") matches .error _

/- Outside the ranges of the coefficients (below 200 K): refused. -/
#guard Cert.verifyGasHeatingJson ((airHeating "{\"num\": 0, \"den\": 1}"
  "{\"num\": 1, \"den\": 1}").replace "\"t1\": {\"num\": 300" "\"t1\": {\"num\": 150")
  matches .error _

end Englib.Tests
