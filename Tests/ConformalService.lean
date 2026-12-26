/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Core.Statistics.ConformalGroups.Meaning
import Englib.Cert.Core.Statistics.RiskControl.Meaning

/-!
# Tests: conformal prediction by group, alarms, risk control

`conformal-groups`, `conformal-alarm` and `conformal-risk-control` certificates: accepted ones,
each refusal, and the example files.
-/

namespace Englib.Tests.ConformalService

open Englib.Cert

def whyG (s : String) : String :=
  match verifyConformalGroupsJson s with | .ok _ => "" | .error e => e
def whyA (s : String) : String :=
  match verifyConformalAlarmJson s with | .ok _ => "" | .error e => e
def whyR (s : String) : String :=
  match verifyRiskControlJson s with | .ok _ => "" | .error e => e
def has (s part : String) : Bool := (s.splitOn part).length > 1

/-! ### `conformal-groups` -/

def groups (how rest : String) : String :=
  "{\"kind\":\"conformal-groups\",\"by\":\"" ++ how ++ "\",\"risk\":0.25,\"groups\":[" ++
  "{\"name\":\"bolt\",\"scores\":[0.1,0.4,0.2],\"threshold\":0.4}," ++
  "{\"scores\":[0.3,0.6,0.5],\"threshold\":0.6}," ++ "{\"scores\":[0.3]}]" ++ rest ++ "}"
def sets (s : String) : Option (List (List Nat)) :=
  (verifyConformalGroupsJson s).toOption.map fun V => V.tests.map V.set

#guard whyG (groups "class" "") == ""
-- each class by its own threshold; the third class has none, and is always kept
#guard sets (groups "class" ",\"tests\":[{\"scores\":[0.41,0.6,9]},{\"scores\":[0.4,0.61,0]}]") ==
  some [[1, 2], [0, 2]]
-- a region by one threshold for all the answers
#guard sets (groups "region" (",\"tests\":[{\"scores\":[0.41,0.6,9],\"group\":0}," ++
  "{\"scores\":[0.41,0.6,9,0.3],\"group\":1},{\"scores\":[5],\"group\":2}]")) ==
  some [[], [0, 1, 3], [0]]
#guard has (whyG (groups "colour" "")) "\"class\" or \"region\""
#guard has (whyG (groups "class" ",\"tests\":[{\"scores\":[0.1]}]")) "1 scores for 3 classes"
#guard has (whyG (groups "class" ",\"tests\":[{\"scores\":[1,1,1],\"group\":0}]")) "not regions"
#guard has (whyG (groups "region" ",\"tests\":[{\"scores\":[1]}]")) "give the region"
#guard has (whyG (groups "region" ",\"tests\":[{\"scores\":[1],\"group\":3}]")) "3 groups"
#guard has (whyG (groups "region" ",\"tests\":[{\"scores\":[1],\"group\":0,\"label\":1}]"))
  "label: 1"
#guard has (whyG (groups "region" ",\"tests\":[{\"scores\":[1],\"group\":0,\"set\":[0]}]"))
  "are []"
#guard has (whyG "{\"kind\":\"conformal-groups\",\"by\":\"class\",\"risk\":0.25,\"groups\":[]}")
  "at least one group"

/-! ### `conformal-alarm` -/

def alarm (scores t rest : String) : String :=
  "{\"kind\":\"conformal-alarm\",\"risk\":0.25,\"groups\":[{\"scores\":[" ++ scores ++
  "],\"threshold\":" ++ t ++ "}]" ++ rest ++ "}"
def two : String := ",\"inputs\":[{\"score\":0.4},{\"score\":0.41}]"

#guard whyA (alarm "0.1,0.4,0.2" "0.4" (two ++ ",\"alarms\":[1]")) == ""
#guard has (whyA (alarm "0.1,0.4,0.2" "0.4" (two ++ ",\"alarms\":[]"))) "inputs[1] scores above"
#guard has (whyA (alarm "0.1,0.4,0.2" "0.4" (two ++ ",\"alarms\":[0,1]"))) "0 is listed"
#guard has (whyA (alarm "0.1,0.4,0.2" "0.4" (two ++ ",\"alarms\":[1,1]"))) "once"
#guard has (whyA (alarm "0.1,0.4,0.2" "0.3" "")) "must be at least 2/5"
#guard has (whyA (alarm "0.1,0.4" "9" "")) "too few"
#guard has (whyA (alarm "0.1,\"1/0\"" "9" "")) "scores[1]: zero"
#guard has (whyA (alarm "0.1,0.4,0.2" "0.4,\"risk\":1" "")) "between 0 and 1"
-- the p-value of the first score that raises an alarm: 1/4
#guard Statistics.conformalPValue [1 / 10, 2 / 5, 1 / 5] (41 / 100) == 1 / 4
#guard Statistics.conformalPValue [1 / 10, 2 / 5, 1 / 5] (2 / 5) == 1 / 2

/-! ### `conformal-risk-control` -/

def risk (losses chosen : String) (a : String := "0.3") : String :=
  "{\"kind\":\"conformal-risk-control\",\"risk\":" ++ a ++ ",\"bound\":1,\"losses\":[" ++ losses ++
  "],\"chosen\":" ++ chosen ++ "}"
def four : String := "[1,0.5,0],[0.5,0,0],[0,0,0],[0.4,0,0]"

-- 0.5 + 1 ≤ 0.3 · 5; at the first value 1.9 + 1 is more
#guard whyR (risk four "1") == ""
#guard whyR (risk four "2") == ""
#guard has (whyR (risk four "0")) "first position allowed is 1"
-- just below: 0.29 · 5 = 1.45; the last value is always allowed
#guard has (whyR (risk four "1" "0.29")) "first position allowed is 2"
#guard whyR (risk four "2" "0.01") == ""
#guard has (whyR (risk four "3")) "3 values"
#guard has (whyR (risk (four ++ ",[0,0.1,0]") "2")) "losses[4]: the loss grows"
#guard has (whyR (risk (four ++ ",[1.1,0,0]") "2")) "above the bound"
#guard has (whyR (risk (four ++ ",[1,0,-0.1]") "2")) "negative"
#guard has (whyR (risk (four ++ ",[1,1,0.31]") "2")) "do not use the output"
#guard has (whyR (risk (four ++ ",[1,0]") "2")) "2 losses"
#guard has (whyR (risk "" "0")) "at least one calibration item"
#guard has (whyR (risk "[]" "0")) "losses[0]"
#guard has (whyR (risk "[\"1/0\"]" "0")) "zero denominator"

-- the example certificates
#eval show IO Unit from do
  let dir := "examples/certificates/"
  for (why, name, part) in [(whyG, "valid_conformal_groups_class", ""),
      (whyG, "valid_conformal_groups_region", ""), (whyA, "valid_conformal_alarm", ""),
      (whyA, "valid_conformal_alarm_one_group", ""), (whyR, "valid_conformal_risk_control", ""),
      (whyR, "valid_conformal_risk_control_last", ""),
      (whyG, "invalid_conformal_groups_pooled", "must be at least"),
      (whyG, "invalid_conformal_groups_few", "too few"),
      (whyG, "invalid_conformal_groups_wrong_set", "allowed score are"),
      (whyA, "invalid_conformal_alarm_hidden", "is not listed"),
      (whyA, "invalid_conformal_alarm_low", "must be at least"),
      (whyA, "invalid_conformal_alarm_no_group", "give the group"),
      (whyR, "invalid_conformal_risk_control_early", "first position allowed"),
      (whyR, "invalid_conformal_risk_control_grows", "the loss grows"),
      (whyR, "invalid_conformal_risk_control_no_safe_value", "do not use the output")] do
    let e := why (← IO.FS.readFile (dir ++ name ++ ".json"))
    unless (if part == "" then e == "" else has e part) do throw (IO.userError s!"{name}: {e}")

end Englib.Tests.ConformalService
