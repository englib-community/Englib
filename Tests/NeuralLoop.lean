/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Control.NeuralLoop.Meaning

/-!
# Tests: `neural-loop`, a plant steered by a neural network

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
  GraphFast.check (NeuralLoop.query (loop w v e) (#[-r], #[r]) (#[-s], #[s])) t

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

/-! ### Plants given by operations -/

/-- One state, the command `u = −x / 2`, and a plant given by the operations `f` on `(x, u)`. -/
def plant (f : Array GOp) (w : Rat) : NeuralLoop.Plant where
  n := 1
  m := 1
  T := #[#[1]]
  Ti := #[#[1]]
  net := #[.affine 0 #[#[(0, -1 / 2)]] #[0]]
  W := #[w]
  V := #[0]
  E := #[0]
  f := f

/-- `x⁺ = x² + u`: with `u = −x / 2`, from `|x| ≤ 1` to `[−1/16, 3/2]`. -/
def squarePlus : Array GOp :=
  #[.affine 0 #[#[(0, 1)]] #[0], .square 1, .affine 0 #[#[(1, 1)]] #[0], .add 2 3]

/-- The output of a graph at one point, when its operations are exact on fractions. -/
def valueAt (ops : List GOp) (x : Array Rat) : Option (Array Rat) :=
  let r := gBounds ops x x
  if r.1 && r.2.1 == r.2.2 then some r.2.1 else none

#guard valueAt (plant squarePlus 0).ops #[2, 0, 0] == some #[3]
#guard valueAt (plant squarePlus 0).ops #[2, 1 / 2, 4] == some #[3 / 2]
#guard GraphFast.check ((plant squarePlus 0).query (#[-1], #[1]) (#[-9 / 10], #[8 / 5]))
  (.ranges (.leaf [{}, {}]))
#guard !GraphFast.check ((plant squarePlus (1 / 5)).query (#[-1], #[1]) (#[-9 / 10], #[8 / 5]))
  (.ranges (.leaf [{}, {}]))

/-- `x' = f(x, u) + w`, with a period `h`. -/
def flow (f : Array GOp) (h : Rat) : NeuralLoop.Flow := { plant f 1 with period := h }

/- The input is `(z, v, e, d, w)`; the outputs are `h F`, the Euler step `z + h F₀`, and
`z + h F₀ + h² / 2 F'(F + w)`, by hand. -/
#guard valueAt (flow squarePlus 1).ops #[2, 0, 0, 0, 0] == some #[3, 5, 2 + 3 + 6]
#guard valueAt (flow squarePlus (1 / 2)).ops #[2, 0, 0, 1, 1] ==
  some #[4, 7 / 2, 7 / 2 + 1 / 8 * (6 * 9)]
#guard valueAt (flow #[.affine 0 #[#[(0, 1)]] #[0], .recip 1] 1).ops #[2, 0, 0, 0, 0] ==
  some #[1 / 2, 5 / 2, 5 / 2 - 1 / 16]
#guard valueAt (flow #[.affine 0 #[#[(0, 1)]] #[0], .affine 0 #[#[(1, 1)]] #[0], .mul 1 2] 1).ops
  #[2, 0, 0, 0, 0] == some #[-2, 0, 2 - 2 + 1 / 2 * (-2 * -1)]

/- What has no slope here, or reads a node after its own, is refused. -/
#guard Tangent.smooth squarePlus
#guard !Tangent.smooth #[.relu 0]
#guard !Tangent.smooth #[.square 1]

/- A reciprocal of an interval that holds 0. -/
def stage (l u : Rat) : NeuralLoop.Stage := ⟨(#[l], #[u]), (#[-1 / 10], #[1 / 10]), (#[l], #[u])⟩
def inverse : Array GOp := #[.affine 0 #[#[(0, 1)]] #[0], .recip 1]
#guard (flow inverse 1).recipOk (stage 1 2)
#guard !(flow inverse 1).recipOk (stage (1 / 20) 2)
#guard (flow squarePlus 1).recipOk (stage (-1) 1)

/-- In JSON: `x' = u + w` with `u = −x`, by periods of 1/2: `x(h) = x / 2`, exactly. -/
def flowJson (plant : String := "[{\"op\":\"sparse\",\"rows\":[[[1,1]]],\"bias\":[0]}]")
    (period : String := "0.5") (drift : String := "{\"low\":[-0.61],\"high\":[0.61]}")
    (w : String := "0.1") : String :=
  "{\"kind\":\"neural-loop\",\"plant\":" ++ plant ++ ",\"period\":" ++ period ++
  ",\"nodes\":[{\"op\":\"dense\",\"weights\":[[-1]],\"bias\":[0]}],\"disturbance\":[" ++ w ++
  "],\"regions\":[{\"low\":[-1],\"high\":[1],\"drift\":" ++ drift ++
  ",\"during\":{\"low\":[-1],\"high\":[1]}}],\"limits\":[{\"weights\":[1],\"bound\":1}]," ++
  "\"proofs\":[[{\"ranges\":true},{\"backward\":[{},{},{},{},{},{}]}]]}"
def whyFlow (s : String) : String :=
  match Cert.verifyFlowLoopJson s with | .ok _ => "" | .error e => e
def flowMentions (s part : String) : Bool := ((whyFlow s).splitOn part).length > 1
#guard whyFlow flowJson == ""
#guard Cert.refusalOutcome (whyFlow (flowJson (w := "1.1"))) == "not-proved"
#guard Cert.refusalOutcome (whyFlow (flowJson (drift := "{\"low\":[-0.5],\"high\":[0.5]}"))) ==
  "not-proved"
#guard flowMentions (flowJson (drift := "{\"low\":[0],\"high\":[0.6]}")) "below 0 in low"
#guard flowMentions (flowJson (period := "0")) "above 0"
#guard flowMentions (flowJson (plant := "[{\"op\":\"relu\"}]")) "2 numbers for 1 states"
#guard flowMentions (flowJson (plant := "[{\"op\":\"sparse\",\"rows\":[[[1,1]]],\"bias\":[0]}," ++
  "{\"op\":\"relu\"}]")) "no slope here"
#guard flowMentions (flowJson (plant := "[{\"op\":\"sparse\",\"rows\":[[[0,1]]],\"bias\":[0]}," ++
  "{\"op\":\"reciprocal\"}]")) "reciprocal of 0"
-- the same without its period is not read as a plant that goes by steps
#guard match Cert.verifyPlantLoopJson flowJson with | .ok _ => false | .error _ => true

/- The meaning, at every real time. -/
example (V : Cert.VerifiedFlowLoop) {x : ℝ → Array ℝ} {H : ℝ}
    (h0 : NeuralLoop.In V.L.toFrame (NeuralLoop.region V.Ss 0).start (x 0))
    (hx : V.L.Motion x H) {t : ℝ} (ht0 : 0 ≤ t) (htH : t ≤ H) :
    ∀ l ∈ V.limits, ∑ i ∈ Finset.range V.L.n, ((at0 l.1 i : ℚ) : ℝ) * at0 (x t) i ≤ l.2 :=
  V.limits_hold h0 hx ht0 htH

/-- There are motions: with `x' = u + w` and `u = −x / 2`, a state at 0 may stay there. -/
example : (flow #[.affine 0 #[#[(1, 1)]] #[0]] 1).Motion (fun _ => #[0]) 5 := by
  intro k _
  refine ⟨fun _ => 0, fun _ => 0, ?_, ?_, fun _ _ => 0, ?_, fun _ _ => rfl,
    fun _ _ => continuousOn_const, fun t _ i hi => ?_⟩
  · intro j hj; obtain rfl : j = 0 := Nat.lt_one_iff.1 hj; simp [flow, plant, at0]
  · intro j hj; obtain rfl : j = 0 := Nat.lt_one_iff.1 hj; simp [flow, plant, at0]
  · intro t _ j hj; obtain rfl : j = 0 := Nat.lt_one_iff.1 hj; simp [flow, plant, at0]
  · obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    have : at0 ((flow #[.affine 0 #[#[(1, 1)]] #[0]] 1).out (at0 #[0]) (at0 #[0])
        (fun _ => 0) fun _ => 0) 0 = 0 := by
      simp [flow, plant, NeuralLoop.Plant.out, NeuralLoop.Plant.joint, NeuralLoop.Plant.command,
        gEval, gRun, node, GOp.evalR, sdotR, NeuralLoop.vec, at0, Array.range, Array.ofFn_succ]
    simpa [this] using hasDerivWithinAt_const ..

end Englib.Tests.NeuralLoop
