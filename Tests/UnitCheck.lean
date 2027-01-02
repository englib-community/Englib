/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: units in equations

Checks of `Englib.Core.UnitCheck` and of the `unit-consistency` checker.
-/

namespace Englib.Tests.UnitCheck

open Englib.UnitCheck

#guard (lookup "km").map (·.1.q) == some 1000
#guard (lookup "mg").map (·.1.q) == some (1 / 1000000)
#guard (lookup "°").map (·.1.e) == some 1
#guard (lookup "mkg").isNone
#guard (lookup "min").map (·.1.q) == some 60

/-- `v_kmh = c · v_ms`. -/
def json (c : String) : String := "{\"kind\": \"unit-consistency\",
  \"quantities\": [{\"name\": \"v\", \"unit\": \"m/s\"}, {\"name\": \"w\", \"unit\": \"km/h\"},
                   {\"name\": \"a\", \"unit\": \"°\"}, {\"name\": \"r\", \"unit\": \"rad\"}],
  \"equations\": [{\"lhs\": \"w\", \"terms\": [{\"coefficient\": " ++ c ++ ",
                                         \"factors\": [{\"quantity\": \"v\"}]}]}]}"

#guard (Cert.verifyUnitConsistencyJson (json "{\"num\": 18, \"den\": 5}")).toBool
#guard !(Cert.verifyUnitConsistencyJson (json "{\"num\": 3, \"den\": 1}")).toBool

/-- `r = π/180 · a`, and a rounded literal within a tolerance. -/
def angle (t : String) : String := "{\"kind\": \"unit-consistency\",
  \"quantities\": [{\"name\": \"a\", \"unit\": \"°\"}, {\"name\": \"r\", \"unit\": \"rad\"}],
  \"equations\": [{\"lhs\": \"r\", \"terms\": [" ++ t ++ "]}]}"

#guard (Cert.verifyUnitConsistencyJson (angle "{\"coefficient\": {\"num\": 1, \"den\": 180},
  \"pi\": 1, \"factors\": [{\"quantity\": \"a\"}]}")).toBool
#guard (Cert.verifyUnitConsistencyJson (angle "{\"coefficient\": {\"num\": 17453293,
  \"den\": 1000000000}, \"tolerance\": {\"num\": 1, \"den\": 1000000},
  \"factors\": [{\"quantity\": \"a\"}]}")).toBool
#guard !(Cert.verifyUnitConsistencyJson (angle "{\"coefficient\": {\"num\": 1, \"den\": 1},
  \"factors\": [{\"quantity\": \"a\"}]}")).toBool

-- the customary units have their exact sizes; two are each other's definition
#guard (lookup "ft").map (·.1.q) == some (3048 / 10000)
#guard (lookup "lbf").map (·.1.q) ==
  (lookup "lb").map (·.1.q * (980665 / 100000))
#guard (lookup "°C").isNone

/-- `t_k = c · t_c + d`, and the same numbers read as °F. -/
def temperature (from_ c d : String) : String := "{\"kind\": \"unit-consistency\",
  \"quantities\": [{\"name\": \"t\", \"unit\": \"" ++ from_ ++ "\"},
    {\"name\": \"k\", \"unit\": \"K\"}],
  \"equations\": [], \"conversions\": [{\"from\": \"t\", \"to\": \"k\",
    \"coefficient\": " ++ c ++ ", \"offset\": " ++ d ++ "}]}"

#guard (Cert.verifyUnitConsistencyJson (temperature "°C" "1" "273.15")).toBool
#guard !(Cert.verifyUnitConsistencyJson (temperature "°C" "1" "273")).toBool
#guard !(Cert.verifyUnitConsistencyJson (temperature "°F" "1" "273.15")).toBool

end Englib.Tests.UnitCheck
