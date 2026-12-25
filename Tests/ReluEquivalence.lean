/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Core.NeuralNetEquiv

/-!
# Tests: `relu-equivalence`, two ReLU networks of the same shape over a box

A small network against copies of it: itself (gap `0`), a copy with a weight and a bias changed
(the least claim the checker computes is accepted, a smaller one refused), a pruned copy, a copy
of another shape (refused), and a network with an affine map per output (a batch normalisation)
against its exact fusion (gap `0`; one number changed: refused). Then the bound of a row, the
JSON fields, the reasons of the refusals, and the example certificates of
`examples/python/relu_equivalence.py`.
-/

open Englib Englib.NeuralNet Englib.Cert

/-- `max(0, x) − max(0, x − 1)`, the input clipped to [0, 1]. -/
def eqClip : List Layer := [⟨[[1], [1]], [0, -1]⟩, ⟨[[1, -1]], [0]⟩]

/-- A copy with one weight and one bias changed. -/
def eqCopy : List Layer := [⟨[[1], [9 / 10]], [0, -1]⟩, ⟨[[1, -1]], [1 / 100]⟩]

/-- The network with its affine maps per output written as none. -/
def plain (net : List Layer) : List PLayer := net.map fun L => { W := L.W, b := L.b }

/-- The greatest bound (`gapsE`, as the checker computes it) of the first output over the cells
of `[l, u]` split in `k`. -/
def eqGap (net1 net2 : List Layer) (l u : List Rat) (k : Nat) : Rat :=
  ((cells l u [k]).map fun c =>
    ((gapsE net1 net2 c.1 c.2 c.1 c.2 (zeros c.1)).2.headD 0)).foldl max 0

-- a network against itself: the same shape, gap exactly 0, on every cell
#guard (cells [-1] [2] [3]).all fun c =>
  gapsE eqClip eqClip c.1 c.2 c.1 c.2 (zeros c.1) == (true, [0])
-- the copy: 0.21, the value of `relu_equivalence` in Python and the true greatest difference
-- (at x = 2: 1 against 2 − 0.8 + 0.01)
#guard eqGap eqClip eqCopy [-1] [2] 3 = 21 / 100
#guard eval eqCopy [2] = [121 / 100] ∧ eval eqClip [2] = [1]
-- the least claim is accepted; a smaller one, and the gap 0, are refused
#guard decide (ReluEquivalenceCheck (plain eqClip) eqCopy [-1] [2] [3] [21 / 100])
#guard !decide (ReluEquivalenceCheck (plain eqClip) eqCopy [-1] [2] [3] [21 / 100 - 1 / 2 ^ 80])
#guard !decide (ReluEquivalenceCheck (plain eqClip) eqCopy [-1] [2] [3] [0])
#guard decide (ReluEquivalenceCheck (plain eqClip) eqClip [-1] [2] [3] [0])
-- a claim of the wrong length is refused
#guard !decide (ReluEquivalenceCheck (plain eqClip) eqCopy [-1] [2] [3] [1, 1])
-- the bound is symmetric here: the copy as the first network gives the same gap
#guard eqGap eqCopy eqClip [-1] [2] 3 = 21 / 100

-- a pruned copy: the weight 1/50 of a wider network set to 0; on [0, 1]² the outputs differ by
-- at most 1/50 (the pruned weight times the largest input)
/-- A network 2-2-1 with one small weight. -/
def eqWide : List Layer := [⟨[[1, 1 / 50], [-1, 2]], [0, 0]⟩, ⟨[[1, 1]], [0]⟩]
/-- Its pruned copy. -/
def eqPruned : List Layer := [⟨[[1, 0], [-1, 2]], [0, 0]⟩, ⟨[[1, 1]], [0]⟩]
#guard (gapsE eqWide eqPruned [0, 0] [1, 1] [0, 0] [1, 1] [0, 0]) = (true, [1 / 50])
#guard decide (ReluEquivalenceCheck (plain eqWide) eqPruned [0, 0] [1, 1] [2, 2] [1 / 50])
#guard !decide (ReluEquivalenceCheck (plain eqWide) eqPruned [0, 0] [1, 1] [2, 2] [1 / 51])

-- other shapes are refused whatever the claim: fewer layers, fewer rows, shorter rows, a bias
-- missing
#guard (gapsE eqClip [⟨[[1]], [0]⟩] [-1] [2] [-1] [2] [0]).1 = false
#guard (gapsE eqClip [⟨[[1]], [0]⟩, ⟨[[1]], [0]⟩] [-1] [2] [-1] [2] [0]).1 = false
#guard (gapsE eqClip [⟨[[1], [1]], [0, -1]⟩, ⟨[[1]], [0]⟩] [-1] [2] [-1] [2] [0]).1 = false
#guard (gapsE eqClip [⟨[[1], [1]], [0]⟩, ⟨[[1, -1]], [0]⟩] [-1] [2] [-1] [2] [0]).1 = false
#guard sameRows [[1, 2]] [0] [[3, 4]] [5] ∧ !sameRows [[1, 2]] [0] [[3]] [5] ∧
  !sameRows [[1, 2]] [0] [[3, 4], [5, 6]] [5, 6] ∧ !sameRows [[1, 2]] [0] [[3, 4]] []

-- the bound of a row: equal rows carry `Σ |w_i| e_i` only; a changed weight adds the range of
-- the difference over the box, a changed bias its magnitude; the smaller of the two forms wins
#guard rowDiff [1, -2] 3 [1, -2] 3 [0, 0] [1, 1] [0, 0] [1, 1] [1 / 10, 1 / 10] = 3 / 10
#guard rowDiff [1, -2] 3 [1, -2] 3 [0, 0] [1, 1] [0, 0] [1, 1] [0, 0] = 0
#guard rowDiff [1, 0] 0 [3 / 2, 0] 0 [0, 0] [1, 1] [0, 0] [1, 1] [0, 0] = 1 / 2
#guard rowDiff [1, 0] 0 [1, 0] (-1 / 4) [0, 0] [1, 1] [0, 0] [1, 1] [0, 0] = 1 / 4
-- a difference of weights and one of biases of opposite signs cancel in part
#guard rowDiff [1] 0 [3 / 2] (-1 / 4) [0] [1] [0] [1] [0] = 1 / 4
-- the second box is used when it is the smaller one
#guard rowDiff [1] 0 [2] 0 [0] [4] [0] [1] [0] = 1

/-- `eqClip` with an affine map per output after each dense map: factors 2 and 1/3 and shifts
1/2 and 0 after the first, a shift of 5 after the second. -/
def eqNorm : List PLayer :=
  [{ W := [[1], [1]], b := [0, -1], scale := some [2, 1 / 3], shift := some [1 / 2, 0] },
    { W := [[1, -1]], b := [0], shift := some [5] }]

-- the fusion: row i times its factor, the bias times the factor plus the shift
#guard (eqNorm.map PLayer.fuse).map (fun L => (L.W, L.b)) =
  [([[2], [1 / 3]], [1 / 2, -1 / 3]), ([[1, -1]], [5])]
-- the two forms give the same outputs (`evalP_eq_eval`), here at a few inputs
#guard [-1, 0, 1 / 2, 3 / 2, 2].all fun x =>
  evalP eqNorm [x] == eval (eqNorm.map PLayer.fuse) [x]
#guard evalP eqNorm [3 / 2] = [25 / 3]
-- the network against its exact fusion: gap 0 proved; one number of the fusion changed: refused
#guard decide (ReluEquivalenceCheck eqNorm (eqNorm.map PLayer.fuse) [-1] [2] [1] [0])
#guard !decide (ReluEquivalenceCheck eqNorm
  [⟨[[2], [1 / 3]], [1 / 2, -1 / 3 + 1 / 10 ^ 9]⟩, ⟨[[1, -1]], [5]⟩] [-1] [2] [1] [0])
-- without the maps the fused network is another network
#guard !decide (ReluEquivalenceCheck (plain eqClip) (eqNorm.map PLayer.fuse) [-1] [2] [1] [0])
-- a missing map changes nothing
#guard ((plain eqClip).map PLayer.fuse).map (fun L => (L.W, L.b)) =
  eqClip.map fun L => (L.W, L.b)

/-- A certificate for `eqClip` against `eqCopy`, with the given extra fields of the first layer
and gap. -/
def eqJson (extra gap : String) : String :=
  "{\"kind\":\"relu-equivalence\"," ++
  "\"layers\":[{\"weights\":[[1],[1]],\"bias\":[0,-1]" ++ extra ++ "}," ++
  "{\"weights\":[[1,-1]],\"bias\":[0]}]," ++
  "\"layers2\":[{\"weights\":[[1],[0.9]],\"bias\":[0,-1]}," ++
  "{\"weights\":[[1,-1]],\"bias\":[0.01]}]," ++
  "\"inputLow\":[-1],\"inputHigh\":[2],\"splits\":[3],\"gap\":" ++ gap ++ "}"

#guard (verifyReluEquivalenceJson (eqJson "" "[0.21]")).toOption.isSome
#guard (verifyReluEquivalenceJson (eqJson "" "[\"21/100\"]")).toOption.isSome
#guard (verifyReluEquivalenceJson (eqJson "" "[0.2099]")).toOption.isNone
#guard (verifyReluEquivalenceJson (eqJson "" "[0]")).toOption.isNone
-- a factor of 1 and a shift of 0 change nothing; other maps change the first network
#guard (verifyReluEquivalenceJson (eqJson ",\"scale\":[1,1],\"shift\":[0,0]" "[0.21]")
  ).toOption.isSome
#guard (verifyReluEquivalenceJson (eqJson ",\"scale\":[2,1]" "[0.21]")).toOption.isNone
#guard (verifyReluEquivalenceJson (eqJson ",\"shift\":[1,0]" "[0.21]")).toOption.isNone
-- shapes and names
#guard (verifyReluEquivalenceJson (eqJson "" "[0.21, 0.21]")).toOption.isNone
#guard (verifyReluEquivalenceJson
  ((eqJson "" "[0.21]").replace "relu-equivalence" "relu-bounds")).toOption.isNone

/-- Whether a certificate is refused with a message starting with `start`. -/
def refusedWith (s start : String) : Bool :=
  match verifyReluEquivalenceJson s with
  | .error e => e.startsWith start
  | .ok _ => false

-- the reasons given for a refusal
#guard refusedWith (eqJson "" "[0.2]") "gap[0]: the propagated bound 0.21"
#guard refusedWith (eqJson ",\"scale\":[2]" "[0.21]") "layers[0].scale: expected 2 entries"
#guard refusedWith (eqJson ",\"shift\":[0,0,0]" "[0.21]") "layers[0].shift: expected 2 entries"
#guard refusedWith ((eqJson "" "[0.21]").replace "[[1],[0.9]],\"bias\":[0,-1]"
  "[[1]],\"bias\":[0]") "layers2[0].weights: 1 rows for the 2 of layers[0]"
#guard refusedWith ((eqJson "" "[0.21]").replace "{\"weights\":[[1,-1]],\"bias\":[0.01]}"
  "{\"weights\":[[1,-1]],\"bias\":[0.01]},{\"weights\":[[1]],\"bias\":[0]}")
  "layers2: 3 layers for the 2 of layers"
#guard refusedWith ((eqJson "" "[0.21]").replace "[[1,-1]],\"bias\":[0.01]"
  "[[1]],\"bias\":[0.01]") "layers2[1].weights[0]: expected 2 entries"
-- an affine map per output on the second network is refused, not ignored
#guard refusedWith ((eqJson "" "[0.21]").replace "\"bias\":[0.01]"
  "\"bias\":[0.01],\"shift\":[0]") "layers2[1]: scale and shift are read on the first"
#guard refusedWith ((eqJson "" "[0.21]").replace "\"inputHigh\":[2]" "\"inputHigh\":[-2]")
  "inputHigh[0]"

-- the report of the command-line checker: verdict, and the exact fusion named
#guard match Englib.Cert.Kinds.CoreNeuralNetEquiv.kinds with
  | [⟨"relu-equivalence", .json f, _⟩] =>
    (match Englib.Run.Json.parse (eqJson "" "[0.21]") >>= f with
      | .ok (v, msg, _) => v == "bounded" && (msg.splitOn "2 layers, 3 cells").length == 2
      | .error _ => false)
  | _ => false

-- the example certificates: a pruned copy, copies with weights rounded to binary32 and to 3
-- decimal digits, and a batch normalisation fused with gap 0 (valid); half the gap of the pruned
-- copy, a fused network with one weight changed and gap 0, and another width (refused)
#eval show IO Unit from do
  let dir := "examples/certificates/"
  for f in ["pruned", "binary32", "decimal", "batch_norm_fused"] do
    match verifyReluEquivalenceJson
      (← IO.FS.readFile (dir ++ "valid_relu_equivalence_" ++ f ++ ".json")) with
    | .ok _ => pure ()
    | .error e => throw (IO.userError s!"valid example {f} refused: {e}")
  for (f, why) in [("pruned_tight", "gap[0]: the propagated bound"),
      ("batch_norm_changed", "gap[0]: the propagated bound"),
      ("other_width", "layers2[1].weights: 7 rows for the 8 of layers[1]")] do
    match verifyReluEquivalenceJson
      (← IO.FS.readFile (dir ++ "invalid_relu_equivalence_" ++ f ++ ".json")) with
    | .ok _ => throw (IO.userError s!"invalid example {f} accepted")
    | .error e =>
      unless e.startsWith why do
        throw (IO.userError s!"invalid example {f} refused for another reason: {e}")

-- the fused example claims the gap 0 and has affine maps in its first network; the gaps of the
-- three copies are in the order binary32 < decimal < pruned
#eval show IO Unit from do
  let dir := "examples/certificates/valid_relu_equivalence_"
  let read (f : String) : IO VerifiedReluEquivalence := do
    IO.ofExcept (verifyReluEquivalenceJson (← IO.FS.readFile (dir ++ f ++ ".json")))
  let F ← read "batch_norm_fused"
  unless F.G == [0] && F.net1.any (·.scale.isSome) do
    throw (IO.userError "the fused example does not claim the gap 0 with affine maps")
  let P ← read "pruned"
  let B ← read "binary32"
  let D ← read "decimal"
  unless leAll B.G D.G && leAll D.G P.G && !leAll P.G D.G && !leAll D.G B.G do
    throw (IO.userError "the gaps are not in the expected order")
