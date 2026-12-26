/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Core.TreeEnsemble.Meaning
import Mathlib.Basic.Real.Basic

/-!
# Tests: `tree-ensemble-proof`, claims and trends of ensembles of decision trees

Two trees of one input whose largest leaves cannot be reached together: a proof needs one split. The
two rules of comparison differ exactly at a threshold; missing values; trends by tree and by sum;
rounding; malformed certificates. Checked when `Tests` is built: `#guard` fails the build if its
Boolean is `false`.
-/

open Englib TreeEnsemble

namespace Englib.Tests.TreeEnsembleProof

/- The two rules of comparison differ at the threshold only. -/
#guard rankQ .lt #[1, 2] 1 == 1 && rankQ .le #[1, 2] 1 == 0
#guard rankQ .lt #[1, 2] 0 == 0 && rankQ .le #[1, 2] 3 == 2

/-- Up (0 then 1) and down (1 then 0) at the threshold 1: the sum is 1 everywhere. -/
def updown : List (Rat × Tree) :=
  [(1, .node 0 0 false (.leaf 0) (.leaf 1)), (1, .node 0 0 false (.leaf 1) (.leaf 0))]
def whole : Array Dom := #[⟨0, 1, false⟩]
def cut : Splits := .split 0 0 false .leaf .leaf

#guard !boundOk 1 whole updown 1 false .leaf
#guard boundOk 1 whole updown 1 false cut
#guard !boundOk 1 whole updown 1 true cut
#guard boundOk 1 whole updown (3 / 2) true cut
#guard !boundOk 1 whole updown (99 / 100) false cut
/- A split of an input that does not exist proves nothing, and the unit 0 is refused. -/
#guard !boundOk 1 whole updown 1 false (.split 7 0 false .leaf .leaf)
#guard !boundOk 0 whole updown 1 false cut
/- The sum never changes when the input passes the cut, although each tree does. -/
#guard stepOk whole 0 updown 0 (some .leaf)
#guard !stepOk whole 0 updown 0 none
#guard stepOk whole 0 (updown.take 1) 0 none
#guard !stepOk whole 0 (updown.drop 1) 0 (some .leaf)

/-- A certificate on these two trees, one tree sending missing values left and the other right. -/
def cert (rest : String) (cmp : String := "<") (box : String := "[0],\"inputHigh\":[2]") :
    String :=
  "{\"kind\":\"tree-ensemble-proof\",\"comparison\":\"" ++ cmp ++ "\",\"cuts\":[[1]],\
  \"base\":[0.5],\"trees\":[{\"nodes\":[[0,0],0,1]},{\"nodes\":[[0,0,1],1,0]}],\
  \"inputLow\":" ++ box ++ "," ++ rest ++ "}"
/-- The message of a refusal (empty if it passes). -/
def why (s : String) : String :=
  match Cert.verifyTreeEnsembleJson s with | .ok _ => "" | .error e => e
def passes (s : String) : Bool := why s == ""
def mentions (s part : String) : Bool := ((why s).splitOn part).length > 1
def claim (b : String) (more : String := ",\"proof\":[[0,0],0,0]") : String :=
  "\"claims\":[{\"objective\":[1],\"bound\":" ++ b ++ more ++ "}]"
def trend (more : String) : String := "\"trends\":[{\"input\":0," ++ more ++ "}]"

#guard passes (cert (claim "1.5"))
#guard Cert.refusalOutcome (why (cert (claim "1.5" ""))) == "not-proved"
#guard mentions (cert (claim "1.49")) "where input 0 < 1"
#guard mentions (cert (claim "1.5" ",\"strict\":true,\"proof\":[[0,0],0,0]")) "less than"
/- Without its upper part, the box reaches one leaf of each tree: no split is needed. At the
threshold itself, `<` and `<=` differ. -/
#guard passes (cert (claim "1.5" "") "<" "[0],\"inputHigh\":[0.99]")
#guard !passes (cert (claim "1.5" "") "<" "[0],\"inputHigh\":[1]")
#guard passes (cert (claim "1.5" "") "<=" "[0],\"inputHigh\":[1]")
/- No bounds. -/
#guard passes (cert (claim "1.5") "<" "[null],\"inputHigh\":[null]")
/- A missing value takes 1 from both trees. -/
#guard mentions (cert (claim "1.5" ++ ",\"mayBeMissing\":[0]")) "add up to 2"
#guard passes (cert (claim "2.5" ++ ",\"mayBeMissing\":[0]"))
#guard passes (cert (claim "2.5" "" ++ ",\"alwaysMissing\":[0]"))
/- Trends. -/
#guard passes (cert (trend "\"direction\":\"up\""))
#guard passes (cert (trend "\"direction\":\"down\""))
#guard mentions (cert (trend "\"direction\":\"up\",\"eachTree\":true")) "a tree alone"
#guard mentions (cert (trend "\"direction\":\"up\",\"tolerance\":1,\"eachTree\":true"))
  "no tolerance"
#guard mentions (cert (trend "\"direction\":\"up\"" ++ ",\"alwaysMissing\":[0]")) "always missing"
/- Rounding: the bound is not enough by itself in binary16, nor is a trend without tolerance. -/
#guard mentions (cert (claim "1.5" ++ ",\"format\":\"binary16\"")) "leaves room for"
#guard passes (cert (claim "1.51" ++ ",\"format\":\"binary16\""))
#guard mentions (cert (trend "\"direction\":\"up\"" ++ ",\"format\":\"binary16\"")) "tolerance"
#guard passes (cert (trend "\"direction\":\"up\",\"tolerance\":0.01" ++
  ",\"format\":\"binary16\""))
#guard passes (cert (claim "1.6" ++ ",\"baseError\":[0.1]"))
#guard !passes (cert (claim "1.59" ++ ",\"baseError\":[0.1]"))
/- The ends of the box must be numbers of the format of the inputs. -/
#guard passes (cert (claim "1.5" ++ ",\"inputFormat\":\"binary32\""))
#guard mentions
  (cert (claim "1.5" ++ ",\"inputFormat\":\"binary32\"") "<" "[0.1],\"inputHigh\":[2]")
  "round them outwards"
/- Malformed certificates. -/
#guard mentions (cert (claim "1.5" ",\"proof\":[[0,0],0]")) "two sides"
#guard mentions (cert (claim "1.5" ",\"proof\":[0,0]")) "after the end"
#guard mentions (cert (claim "1.5" ",\"proof\":[]")) "empty"
#guard mentions (cert (claim "1.5" ",\"proof\":[[4,0],0,0]")) "does not exist"
#guard mentions (cert (claim "1.5" ",\"proof\":[1]")) "a leaf of a proof is 0"
#guard mentions (cert (claim "1.5") "=<") "comparison"
#guard mentions (cert "\"claims\":[]") "at least one"
#guard mentions (cert (claim "1.5") "<" "[3],\"inputHigh\":[2]") "below"
#guard mentions (cert (claim "1.5" ++ ",\"divisor\":0")) "divisor"
#guard mentions (cert "\"claims\":[{\"above\":[0,0]}]") "two different outputs"

/- The checked statement, for real inputs: both rules, both sides. -/
example (V : Cert.VerifiedTreeEnsemble) (C : Claim) (hC : C ∈ V.claims) (x : ℕ → Option ℝ)
    (hx : InBox V.box x) (y : ℕ → ℚ)
    (hy : ∀ c < V.M.base.size, V.M.Runs V.F V.e x c (y c)) :
    ((List.range V.M.base.size).map fun c => C.w.getD c 0 * y c).sum ≤ C.bound :=
  (V.claims_hold hC hx hy).1

end Englib.Tests.TreeEnsembleProof
