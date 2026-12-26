/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Control.NeuralLoop.Meaning

/-!
# Tests: `neural-loop`, a plant steered by a neural network at every step

A plant with one state, small enough to check by hand, and what is refused. Checked when `Tests` is
built.
-/

open Englib NeuralNet Control NeuralNet.GraphProof

namespace Englib.Tests.NeuralLoop

/-- `x⁺ = 3/2 x + u + w`, with the command `u = −min(1, max(−1, x))`, made of two ReLUs: unstable
without the command, which is limited to 1. -/
def loop (w v e : Rat) : NeuralLoop.Loop where
  n := 1
  m := 1
  A := #[#[3 / 2]]
  B := #[#[1]]
  c := #[0]
  T := #[#[1]]
  Ti := #[#[1]]
  net := #[.affine 0 #[#[(0, 1)], #[(0, 1)]] #[1, -1], .relu 1,
    .affine 2 #[#[(0, -1), (1, 1)]] #[1]]
  W := #[w]
  V := #[v]
  E := #[e]

/-- A step from `|x| ≤ r` to `|x| ≤ s`, in three cases: below −1, between, and above 1. -/
def goes (w v e r s : Rat) : Bool :=
  let two : Tree := .ranges (.leaf [{}, {}])
  let t : Tree := if r ≤ 1 then two else .split 0 0 (-1) two (.split 0 0 1 two two)
  GraphProof.check (NeuralLoop.query (loop w v e) (#[-r], #[r]) (#[-s], #[s])) t

/- For |x| ≤ 1 the loop is x⁺ = x / 2: the region halves. A disturbance of 1/2 keeps it. -/
#guard goes 0 0 0 1 (1 / 2)
#guard !goes 0 0 0 1 (49 / 100)
#guard goes (1 / 2) 0 0 1 1
#guard !goes (51 / 100) 0 0 1 1
/- An error of the command counts like the disturbance; one of the measure, with the gain. -/
#guard goes (1 / 4) (1 / 4) 0 1 1
#guard !goes (1 / 4) (26 / 100) 0 1 1
#guard goes 0 0 (1 / 4) (3 / 4) (5 / 8)
#guard !goes 0 0 (1 / 4) (3 / 4) (62 / 100)
/- Beyond |x| = 2 the command cannot hold the plant: x⁺ = 3/2 x − 1 > x. -/
#guard goes 0 0 0 2 2
#guard !goes 0 0 0 (21 / 10) (21 / 10)

/- The steps of a chain, the last one to itself; a limit in a region. -/
#guard (NeuralLoop.steps [(#[1], #[2]), (#[3], #[4])]).length = 2
#guard NeuralLoop.limitOk (loop 0 0 0) (#[-1], #[2]) (#[-3], 3)
#guard !NeuralLoop.limitOk (loop 0 0 0) (#[-1], #[2]) (#[-3], 29 / 10)

/-- In JSON: the same plant with a tanh, `u = −tanh x`, on `|x| ≤ 1`. -/
def json (w : String) (more : String := "") : String :=
  "{\"kind\":\"neural-loop\",\"A\":[[1.5]],\"B\":[[1]],\"nodes\":[{\"op\":\"tanh\"},\
  {\"op\":\"dense\",\"weights\":[[-1]],\"bias\":[0]}],\"disturbance\":[" ++ w ++ "]," ++ more ++
  "\"regions\":[{\"low\":[-1],\"high\":[1]}],\"proofs\":[[{\"split\":[0,0]},{\"ranges\":true},\
  {\"backward\":[{},{}]},{\"ranges\":true},{\"backward\":[{},{}]}]]}"
def why (s : String) : String :=
  match Cert.verifyNeuralLoopJson s with | .ok _ => "" | .error e => e
def mentions (s part : String) : Bool := ((why s).splitOn part).length > 1
#guard why (json "0.2") == ""
#guard why (json "0.2" "\"limits\":[{\"weights\":[1],\"bound\":1}],") == ""
#guard Cert.refusalOutcome (why (json "0.3")) == "not-proved"
#guard mentions (json "0.2" "\"limits\":[{\"weights\":[1],\"bound\":0.9}],") "region 0"
#guard mentions (json "-0.2") "at least 0"
#guard mentions (json "0.2" "\"basis\":[[2]],") "both or neither"
#guard mentions (json "0.2" "\"basis\":[[2]],\"inverse\":[[1]],") "not the identity"
#guard why (json "0.2" "\"basis\":[[1]],\"inverse\":[[1]],") == ""

/- The meaning: every motion, at every time. -/
example (V : Cert.VerifiedNeuralLoop) {x : ℕ → Array ℝ}
    (h0 : NeuralLoop.In V.L (NeuralLoop.region V.Ss 0) (x 0))
    (hx : ∀ t, NeuralLoop.Next V.L (x t) (x (t + 1))) (t : ℕ) :
    NeuralLoop.In V.L (NeuralLoop.region V.Ss t) (x t) :=
  V.stays h0 hx t

end Englib.Tests.NeuralLoop
