/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Core.NeuralNetDeployed.Meaning

/-!
# Tests: `relu-deployed`, claims on a network as it runs

The network `max(0, x)` on `[0, 1]`, in binary16 and in 8-bit integers: the least bound that the gap
allows is accepted and a smaller one refused; the gaps, the claims and the arithmetic must all be
there. Checked when `Tests` is built: `#guard` fails the build if its Boolean is `false`.
-/

open Englib NeuralNet

namespace Englib.Tests.ReluDeployed

/- The bounds of claims are lowered by `Σ |c_k| G_k`, with equality allowed. -/
#guard Deployed.claimsOk [1 / 4, 1] [([-2, 1], 3)] [([-2, 1], 3 / 2)]
#guard !Deployed.claimsOk [1 / 4, 1] [([-2, 1], 3)] [([-2, 1], 8 / 5)]
#guard !Deployed.claimsOk [1 / 4, 1] [([-2, 1], 3)] [([2, 1], 0)]
#guard !Deployed.claimsOk [0] [([1], 3)] []
#guard Deployed.anyOk [1] [{ a := [1], c := [1], d := 2, strict := true }]
  [{ a := [1], c := [1], d := 1, strict := true }]
#guard !Deployed.anyOk [1] [{ a := [1], c := [1], d := 2, strict := true }]
  [{ a := [1], c := [1], d := 1 }]

/-- A certificate on `max(0, x)` over `[0, 1]`: the claim, the arithmetic, the gap. The tree is one
leaf: the output is the hidden value, at most 1 on the intervals. -/
def cert (claim how gap : String) : String :=
  "{\"kind\":\"relu-deployed\",\"layers\":[{\"weights\":[[1]],\"bias\":[0]},\
  {\"weights\":[[1]],\"bias\":[0]}],\"inputLow\":[0],\"inputHigh\":[1]," ++ claim ++ how ++
  "\"gap\":[" ++ gap ++ "],\"nodes\":[{\"leaf\":[{\"fact\":[0,1,0],\"m\":-1}]}]}"
def atMost (d : String) : String := "\"objective\":[1],\"bound\":\"" ++ d ++ "\","
def half : String := "\"float\":{\"format\":\"binary16\"},"
/-- The integer network: scale `1/255` from the zero point `−128`, weight `127` at scale `1/127`. -/
def int8 : String :=
  "\"integers\":{\"rounding\":\"tiesAway\",\"inputScale\":\"1/255\",\"inputMin\":-128,\
  \"inputMax\":127,\"layers\":[{\"weights\":[[127]],\"bias\":[0],\"inputZero\":-128,\
  \"multiplier\":[\"1/127\"],\"outputZero\":-128,\"outputMin\":-128,\"outputMax\":127},\
  {\"weights\":[[127]],\"bias\":[0],\"inputZero\":-128,\"multiplier\":[\"1/255\"],\
  \"outputZero\":0,\"outputMin\":-128,\"outputMax\":127}],\
  \"outputScales\":[\"1/255\",\"1/127\"]},"
/-- The message of a refusal (empty if it passes). -/
def why (s : String) : String :=
  match Cert.verifyReluDeployedJson s with | .ok _ => "" | .error e => e
def mentions (s part : String) : Bool := ((why s).splitOn part).length > 1

/- Accepted with the gap 1/100 as room; refused with less, although `y ≤ 1` holds exactly. -/
#guard why (cert (atMost "101/100") half "\"1/100\"") == ""
#guard mentions (cert (atMost "1009/1000") half "\"1/100\"") "lowered by the gaps"
#guard Cert.refusalOutcome (why (cert (atMost "1") half "\"1/100\"")) == "not-proved"
/- A gap smaller than the rounding allows is refused. -/
#guard mentions (cert (atMost "2") half "0") "gap[0]"
/- The same in integers. -/
#guard why (cert (atMost "51/50") int8 "\"1/50\"") == ""
#guard mentions (cert (atMost "101/100") int8 "\"1/50\"") "lowered by the gaps"
#guard mentions (cert (atMost "2") int8 "\"1/1000\"") "gap[0]"
/- The arithmetic: exactly one. -/
#guard mentions (cert (atMost "2") "" "1") "give one of them"
#guard mentions (cert (atMost "2") (half ++ int8) "1") "give one of them"
/- Further claims, and at least one of several, are lowered as well. -/
#guard why (cert "\"claims\":[{\"objective\":[1],\"bound\":\"101/100\"}]," half "\"1/100\"") == ""
#guard why (cert "\"claims\":[{\"objective\":[1],\"bound\":1}]," half "\"1/100\"") != ""
def either (d : String) : String := "\"anyOf\":[{\"objective\":[1],\"bound\":\"" ++ d ++ "\"}],"
def anyCert (d : String) : String :=
  (cert (either d) half "\"1/100\"").replace "{\"fact\":[0,1,0],\"m\":-1}"
    "{\"fact\":[5,0,0],\"m\":1},{\"fact\":[0,1,0],\"m\":-1}"
#guard why (anyCert "101/100") == ""
#guard why (anyCert "1") != ""

/- The meaning: what is proved is about any run of the deployed network. -/
example (V : Cert.VerifiedReluDeployed) {x y : List ℚ} (hx : InBox V.P.Q.lo V.P.Q.hi x)
    (hP : Farkas.InPoly V.P.X.A V.P.X.b x) (hy : V.D.Runs x y) :
    ∀ cd ∈ V.claims, dot cd.1 y ≤ cd.2 :=
  V.holds hx hP hy

end Englib.Tests.ReluDeployed
