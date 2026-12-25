/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Core.NeuralNetProof.Meaning

/-!
# Tests: `relu-proof` on polytopes of inputs, with several claims

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests.ReluProofPolytope

open NeuralNet NeuralNet.Farkas

/- The network max(0, x) − max(0, x − 1) clips x to [0, 1]. On the box [−1, 2] cut by the
constraint x ≤ 1/2 its output is at most 1/2. One split on the first hidden neuron: inactive,
y = 0 − a₁ ≤ 0; active, y = x − a₁ ≤ x ≤ 1/2, by the affine maps, a₀ = z₀ and the constraint
(fact kind 4, multiplier 1). -/
def clip : List Layer := [⟨[[1], [1]], [0, -1]⟩, ⟨[[1, -1]], [0]⟩]
def clipQ (d : Rat) : Query := ⟨clip, [-1], [2], [1], d⟩
/-- The constraint `x ≤ 1/2`. -/
def half : Extra := { A := [[1]], b := [1 / 2] }
def inactive : List Entry := [(0, 1, 0, -1)]
def active : List Entry := [(0, 1, 0, -1), (3, 0, 0, -1), (0, 0, 0, -1), (4, 0, 0, 1)]
def tree : PTree := .split (1, 0) 0 (.leaf inactive) (.leaf active)
#guard check (prep (clipQ (1 / 2)) half) tree
/- Without the constraint the claim is false (y(1) = 1), and the leaf is refused. -/
#guard !check (prep (clipQ (1 / 2))) tree
/- A claim tighter than the constraint allows is refused. -/
#guard !check (prep (clipQ (2 / 5)) half) tree
/- The constraint with a negative multiplier, on a layer other than 0, or a constraint that does
not exist, is refused. -/
#guard !check (prep (clipQ (1 / 2)) half)
  (.split (1, 0) 0 (.leaf inactive) (.leaf ((active.take 3) ++ [(4, 0, 0, -1)])))
#guard !check (prep (clipQ (1 / 2)) half)
  (.split (1, 0) 0 (.leaf inactive) (.leaf ((active.take 3) ++ [(4, 1, 0, 1)])))
#guard !check (prep (clipQ (1 / 2)) half)
  (.split (1, 0) 0 (.leaf inactive) (.leaf ((active.take 3) ++ [(4, 0, 1, 1)])))
/- The constraint may also prove a lemma, `x ≤ 1/2` on the input (variable `(0, 0)`). -/
#guard check (prep (clipQ (1 / 2)) half) (.lemma (0, 0) true (1 / 2) [(4, 0, 0, 1)] tree)
#guard !check (prep (clipQ (1 / 2)) half) (.lemma (0, 0) true (1 / 4) [(4, 0, 0, 1)] tree)

/- Two claims, y ≤ 1/2 and y ≤ 1: each leaf proves both (the second by the proof of
`Tests/VerificationValidation.lean`). A leaf that proves only the first is refused. -/
def two : Extra := { half with more := [([1], 1)] }
def activeOne : List Entry :=
  [(0, 0, 0, -1), (0, 0, 1, 1), (3, 0, 0, -1), (1, 0, 1, 1), (0, 1, 0, -1)]
def tree2 : PTree :=
  .split (1, 0) 0 (.leaves [inactive, inactive]) (.leaves [active, activeOne])
#guard check (prep (clipQ (1 / 2)) two) tree2
#guard !check (prep (clipQ (1 / 2)) two) tree
#guard !check (prep (clipQ (1 / 2)) two)
  (.split (1, 0) 0 (.leaves [inactive, inactive]) (.leaves [active]))
/- A false second claim, y ≤ 2/5, is refused. -/
#guard !check (prep (clipQ (1 / 2)) { half with more := [([1], 2 / 5)] }) tree2

/- The same in JSON: old certificates are read as before, and the new fields `inputConstraints`,
`claims` and `leaves` give the polytope and the claims. -/
def layersJ : String :=
  "\"layers\":[{\"weights\":[[1],[1]],\"bias\":[0,-1]},{\"weights\":[[1,-1]],\"bias\":[0]}],\
  \"inputLow\":[-1],\"inputHigh\":[2]"
def oldJ : String :=
  "{\"kind\":\"relu-proof\"," ++ layersJ ++ ",\"objective\":[1],\"bound\":1,\"nodes\":[\
  {\"split\":[0,0]},{\"leaf\":[{\"fact\":[0,1,0],\"m\":-1}]},\
  {\"leaf\":[{\"fact\":[0,0,0],\"m\":-1},{\"fact\":[0,0,1],\"m\":1},{\"fact\":[3,0,0],\"m\":-1},\
  {\"fact\":[1,0,1],\"m\":1},{\"fact\":[0,1,0],\"m\":-1}]}]}"
#guard (Cert.verifyReluProofJson oldJ).isOk
def activeJ : String :=
  "[{\"fact\":[0,1,0],\"m\":-1},{\"fact\":[3,0,0],\"m\":-1},{\"fact\":[0,0,0],\"m\":-1},\
  {\"fact\":[4,0,0],\"m\":1}]"
def polyJ (b : String) : String :=
  "{\"kind\":\"relu-proof\"," ++ layersJ ++ ",\"inputConstraints\":[{\"a\":[1],\"b\":\"1/2\"}],\
  \"objective\":[1],\"bound\":" ++ b ++ ",\"nodes\":[{\"split\":[0,0]},\
  {\"leaf\":[{\"fact\":[0,1,0],\"m\":-1}]},{\"leaf\":" ++ activeJ ++ "}]}"
#guard (Cert.verifyReluProofJson (polyJ "0.5")).isOk
#guard !(Cert.verifyReluProofJson (polyJ "0.4")).isOk
/- Two claims, given as `claims` only (no `objective`): y ≤ 1/2 and y ≤ 1. -/
def claimsJ (b : String) : String :=
  "{\"kind\":\"relu-proof\"," ++ layersJ ++ ",\"inputConstraints\":[{\"a\":[1],\"b\":\"1/2\"}],\
  \"claims\":[{\"objective\":[1],\"bound\":\"1/2\"},{\"objective\":[1],\"bound\":" ++ b ++ "}],\
  \"nodes\":[{\"split\":[0,0]},\
  {\"leaves\":[[{\"fact\":[0,1,0],\"m\":-1}],[{\"fact\":[0,1,0],\"m\":-1}]]},\
  {\"leaves\":[" ++ activeJ ++ ",[{\"fact\":[0,0,0],\"m\":-1},{\"fact\":[0,0,1],\"m\":1},\
  {\"fact\":[3,0,0],\"m\":-1},{\"fact\":[1,0,1],\"m\":1},{\"fact\":[0,1,0],\"m\":-1}]]}]}"
#guard (Cert.verifyReluProofJson (claimsJ "1")).isOk
#guard !(Cert.verifyReluProofJson (claimsJ "0.4")).isOk
/- A `leaves` node needs one list per claim: a third list, even empty, is refused. -/
#guard match Cert.verifyReluProofJson
    ((claimsJ "1").replace "}]]},{\"leaves\"" "}],[]]},{\"leaves\"") with
  | .error e => (e.splitOn "one list of multipliers per claim").length > 1
  | .ok _ => false
/- An input constraint of the wrong length, or a bound without its objective, is refused. -/
#guard !(Cert.verifyReluProofJson ((polyJ "0.5").replace "\"a\":[1]" "\"a\":[1,0]")).isOk
#guard !(Cert.verifyReluProofJson ((polyJ "0.5").replace "\"objective\":[1]," "")).isOk

/- The meaning: every input of the box with x ≤ 1/2 gives y ≤ 1/2 and y ≤ 1 (a certificate
without `anyOf`). -/
example (V : Cert.VerifiedReluProof) (ha : V.X.any = []) {x : List ℚ}
    (hx : InBox V.Q.lo V.Q.hi x) (hP : InPoly V.X.A V.X.b x) :
    dot V.Q.c (eval V.Q.net x) ≤ V.Q.d :=
  V.holds hx hP (V.Q.c, V.Q.d) (by simp [claims, ha])

end Englib.Tests.ReluProofPolytope
