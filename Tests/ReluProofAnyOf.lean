/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Core.NeuralNetProof.Meaning

/-!
# Tests: `relu-proof` with at least one of several claims (`anyOf`)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests.ReluProofAnyOf

open NeuralNet NeuralNet.Farkas

/- The network max(0, x) − max(0, x − 1) clips x to [0, 1]. On [−1, 2] neither y ≤ 1/2 nor
x ≥ 1/2 always holds, but each input meets one of them. -/
def clip : List Layer := [⟨[[1], [1]], [0, -1]⟩, ⟨[[1, -1]], [0]⟩]
def clipQ : Query := ⟨clip, [-1], [2], [], 0⟩
/-- `y ≤ 1/2` or `x ≥ 1/2`; `s` and `t` make them strict. -/
def either (s t : Bool) : Extra :=
  { any := [{ c := [1], d := 1 / 2, strict := s },
      { a := [-1], c := [], d := -1 / 2, strict := t }] }
/- Inactive (x ≤ 0): y = 0 − a₁, so y > 1/2 is impossible: the first claim alone. -/
def inactive : List Entry := [(5, 0, 0, 1), (0, 1, 0, -1)]
/- Active: y > 1/2 and x < 1/2 add up to y − x > 0, but y = x − a₁ ≤ x: both claims together. -/
def active : List Entry :=
  [(5, 0, 0, 1), (5, 0, 1, 1), (0, 1, 0, -1), (3, 0, 0, -1), (0, 0, 0, -1)]
def tree : PTree := .split (1, 0) 0 (.leaf inactive) (.leaf active)
#guard check (prep clipQ (either false false)) tree
/- One strict claim is enough to keep the sum positive: at x = 1/2 the other one holds. -/
#guard check (prep clipQ (either true false)) tree
#guard check (prep clipQ (either false true)) tree
/- With both strict the statement is false at x = 1/2 (y = 1/2), and the same proof is refused. -/
#guard !check (prep clipQ (either true true)) tree
/- Neither claim holds alone, and the proof does not show it. -/
#guard !check (prep clipQ { any := [{ c := [1], d := 1 / 2 }] }) tree
/- Multipliers on broken claims: a negative one, one of a claim that does not exist, and a zero
one that should have made the sum positive are refused. -/
#guard !check (prep clipQ (either false false))
  (.split (1, 0) 0 (.leaf inactive) (.leaf ((5, 0, 0, -1) :: active.drop 1)))
#guard !check (prep clipQ (either false false))
  (.split (1, 0) 0 (.leaf inactive) (.leaf ((5, 0, 2, 1) :: active)))
#guard !check (prep clipQ (either false false)) (.leaf [(5, 0, 0, 0)])
/- An empty leaf proves nothing: the sum of no facts is 0, which is not a contradiction. -/
#guard !check (prep clipQ (either false false)) (.leaf [])
/- Without `any`, the fact "claim 0 is broken" does not exist: an ordinary claim may not suppose
its own negation through it. -/
#guard !check (prep { clipQ with c := [1], d := 1 / 2 }) (.leaf [(5, 0, 0, 1)])
/- A lemma may suppose that every claim is broken: x ≤ 1/2, from the second claim. It is false of
the box, whose inputs go up to 2, and true of the inputs that break both claims. -/
#guard check (prep clipQ (either false false)) (.lemma (0, 0) true (1 / 2) [(5, 0, 1, 1)] tree)
#guard !check (prep clipQ (either false false)) (.lemma (0, 0) true (1 / 4) [(5, 0, 1, 1)] tree)

/- The same in JSON. -/
def anyJ (first second more : String) : String :=
  "{\"kind\":\"relu-proof\",\"layers\":[{\"weights\":[[1],[1]],\"bias\":[0,-1]},\
  {\"weights\":[[1,-1]],\"bias\":[0]}],\"inputLow\":[-1],\"inputHigh\":[2]," ++ more ++
  "\"anyOf\":[" ++ first ++ "," ++ second ++ "],\"nodes\":[{\"split\":[0,0]},\
  {\"leaf\":[{\"fact\":[5,0,0],\"m\":1},{\"fact\":[0,1,0],\"m\":-1}]},\
  {\"leaf\":[{\"fact\":[5,0,0],\"m\":1},{\"fact\":[5,0,1],\"m\":1},{\"fact\":[0,1,0],\"m\":-1},\
  {\"fact\":[3,0,0],\"m\":-1},{\"fact\":[0,0,0],\"m\":-1}]}]}"
def yLow : String := "{\"objective\":[1],\"bound\":\"1/2\"}"
def xHigh : String := "{\"inputs\":[-1],\"bound\":\"-1/2\"}"
def strictly (s : String) : String := s.replace "\"bound\"" "\"strict\":true,\"bound\""
#guard (Cert.verifyReluProofJson (anyJ yLow xHigh "")).isOk
#guard (Cert.verifyReluProofJson (anyJ (strictly yLow) xHigh "")).isOk
/-- The message of a refusal (empty if it passes). -/
def why (s : String) : String :=
  match Cert.verifyReluProofJson s with | .ok _ => "" | .error e => e
def mentions (s part : String) : Bool := ((why s).splitOn part).length > 1
/- Too weak a proof is "not proved"; a certificate that is not well formed is "refused". -/
#guard Cert.refusalOutcome (why (anyJ (strictly yLow) (strictly xHigh) "")) == "not-proved"
#guard mentions (anyJ (strictly yLow) (strictly xHigh) "") "breaks every claim of anyOf"
#guard mentions (anyJ yLow xHigh "\"objective\":[1],\"bound\":1,") "it replaces objective"
#guard mentions (anyJ yLow "{\"bound\":1}" "") "anyOf[1]: give objective, inputs or both"
#guard mentions (anyJ yLow "{\"inputs\":[-1,0],\"bound\":1}" "") "anyOf[1].inputs"
#guard Cert.refusalOutcome (why (anyJ yLow "{\"bound\":1}" "")) == "refused"
#guard mentions ((anyJ yLow xHigh "").replace ("[" ++ yLow ++ "," ++ xHigh ++ "]") "[]")
  "at least one claim"
#guard mentions ((anyJ yLow xHigh "").replace "[5,0,1]" "[5,0,2]") "multiplier 1"

/- The meaning: every input of the box meets one of the claims. -/
example (V : Cert.VerifiedReluProof) (ha : V.X.any ≠ []) {x : List ℚ}
    (hx : InBox V.Q.lo V.Q.hi x) (hP : InPoly V.X.A V.X.b x) :
    ∃ v ∈ V.X.any, v.Holds x (eval V.Q.net x) :=
  V.holds_any ha hx hP

end Englib.Tests.ReluProofAnyOf
