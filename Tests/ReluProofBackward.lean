/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Core.NeuralNetProof.Meaning

/-!
# Tests: `relu-proof` by backward linear bounds (`ranges`, `backward`)

The bound of a ReLU over an interval, with any slope; a network of two hidden layers whose ranges
are narrowed; leaves with given slopes, with constraints and with claims of `anyOf`; and what is
refused. Checked when `Tests` is built: `#guard` fails the build if its Boolean is `false`.
-/

open Englib NeuralNet NeuralNet.Farkas

namespace Englib.Tests.ReluProofBackward

/- `reluConst` is the greatest constant: the triangle of [−1, 3] has slope 3/4 and constant −3/4 for
`−max(0, z)`; the line `z` under `max(0, z)` has the constant 0. -/
#guard reluConst (-1) (-3 / 4) (-1) 3 = -3 / 4
#guard reluConst 1 1 (-1) 3 = 0
#guard reluConst 1 (1 / 2) (-1) 3 = 0
#guard reluConst 1 0 1 3 = 1
/- A slope outside the relaxation is worse, and still true. -/
#guard reluConst 1 2 (-1) 3 = -3
/- On a grid: no `z` breaks the bound. -/
#guard [-2, -1, -1 / 3, 0, 1 / 2, 2].all fun A => [-3, -1, 0, 1 / 5, 1, 4].all fun d =>
  [(-1, 3), (-2, -1), (1, 2), (0, 1), (-1, 0), (1, 1)].all fun (l, u) =>
    (List.range 11).all fun i =>
      let z : Rat := l + (u - l) * i / 10
      decide (d * z + reluConst A d l u ≤ A * max 0 z)

/-- y = max(0, x₁ + x₂) + max(0, x₁ − x₂), at most 2 on [−1, 1]². -/
def toy : List Layer := [⟨[[1, 1], [1, -1]], [0, 0]⟩, ⟨[[1, 1]], [0]⟩]
def atMost (d : Rat) : Query := ⟨toy, [-1, -1], [1, 1], [1], d⟩
def tree : PTree := .split (1, 0) 0 (.back [{}]) (.split (1, 1) 0 (.back [{}]) (.back [{}]))
/- Without a split the bound is that of the triangles, 3; with the splits it is 2, exactly. -/
#guard check (prep (atMost 3)) (.back [{}])
#guard !check (prep (atMost (299 / 100))) (.back [{}])
#guard check (prep (atMost 2)) tree
#guard !check (prep (atMost (199 / 100))) tree
/- Slopes that are given are used: bad ones prove less, and never something false. -/
def sloped (a b : Rat) : PTree := .back [{ slopes := #[[(0, a), (1, b)]] }]
#guard check (prep (atMost 3)) (sloped (-1 / 2) (-1 / 2))
#guard !check (prep (atMost 3)) (sloped 0 0)
#guard check (prep (atMost 4)) (sloped 0 0)
#guard [0, -1 / 4, -1, 1, 7].all fun a => !check (prep (atMost (19 / 10))) (sloped a a)

/- Two hidden layers: max(0, |x| − 1/2), at most 1/2. The ranges found by going back are narrower
than the intervals, and `rootRanges` gives the same. -/
def deep : List Layer :=
  [⟨[[1], [-1]], [0, 0]⟩, ⟨[[1, 1], [1, 1]], [-1 / 2, -1 / 2]⟩, ⟨[[1, 0]], [0]⟩]
def deepQ (d : Rat) : Query := ⟨deep, [-1], [1], [1], d⟩
#guard (prep (deepQ 0)).B0.get (3, 0) = (-1 / 2, 3 / 2)
#guard (ranges (prep (deepQ 0)) (prep (deepQ 0)).B0).get (3, 0) = (-1 / 2, 1 / 2)
#guard rootRanges deep [-1] [1] = ranges (prep (deepQ 0)) (prep (deepQ 0)).B0
#guard check (prep (deepQ (1 / 2))) (.ranges (.back [{}]))
#guard !check (prep (deepQ (1 / 2))) (.back [{}])
/- `checkFrom` with the ranges computed before is the same check. -/
#guard checkFrom (prep (deepQ (1 / 2))) (Thunk.mk fun _ => rootRanges deep [-1] [1])
  (.ranges (.back [{}]))

/- Input constraints: the triangles give y ≤ x₁ + 2, so y ≤ 9/4 where x₁ ≤ 1/4, with the multiplier
1. With none, only y ≤ 3 is shown; a multiplier below 0 is refused. -/
def con (m : List Rat) (d : Rat) : Bool :=
  check (prep (atMost d) { A := [[1, 0]], b := [1 / 4] }) (.back [{ con := m }])
#guard con [1] (9 / 4)
#guard !con [] (9 / 4)
#guard !con [-1] 10

/- `any`: the clip of x to [0, 1] on [−1, 2] has y ≤ 1/2 or x ≥ 1/2. -/
def clip : List Layer := [⟨[[1], [1]], [0, -1]⟩, ⟨[[1, -1]], [0]⟩]
def clipQ : Query := ⟨clip, [-1], [2], [], 0⟩
def either (s t : Bool) : Extra :=
  { any := [{ c := [1], d := 1 / 2, strict := s },
      { a := [-1], c := [], d := -1 / 2, strict := t }] }
def anyTree (w : List Rat) : PTree :=
  .split (1, 0) 0 (.back [{ any := [1, 0] }]) (.back [{ any := w }])
#guard check (prep clipQ (either false false)) (anyTree [1, 1])
#guard check (prep clipQ (either true false)) (anyTree [1, 1])
/- Both strict: false at x = 1/2. One claim alone, or a weight below 0, does not prove it. -/
#guard !check (prep clipQ (either true true)) (anyTree [1, 1])
#guard !check (prep clipQ (either false false)) (anyTree [1, 0])
#guard !check (prep clipQ (either false false)) (anyTree [1, -1])
#guard !check (prep clipQ (either false false)) (anyTree [0, 0])

/- In JSON. -/
def json (nodes : String) (bound : String := "2") : String :=
  "{\"kind\":\"relu-proof\",\"layers\":[{\"weights\":[[1,1],[1,-1]],\"bias\":[0,0]},\
  {\"weights\":[[1,1]],\"bias\":[0]}],\"inputLow\":[-1,-1],\"inputHigh\":[1,1],\
  \"objective\":[1],\"bound\":" ++ bound ++ ",\"nodes\":[" ++ nodes ++ "]}"
def splits : String := "{\"split\":[0,0]},{\"backward\":[{}]},{\"split\":[0,1]},\
  {\"backward\":[{}]},{\"backward\":[{}]}"
def why (s : String) : String :=
  match Cert.verifyReluProofJson s with | .ok _ => "" | .error e => e
def mentions (s part : String) : Bool := ((why s).splitOn part).length > 1
#guard why (json splits) == ""
#guard why (json ("{\"ranges\":true}," ++ splits)) == ""
#guard Cert.refusalOutcome (why (json splits "1.9")) == "not-proved"
#guard mentions (json splits "1.9") "the backward bound leaves room for"
#guard mentions (json "{\"ranges\":false},{\"backward\":[{}]}") "ranges is true"
#guard mentions (json "{\"ranges\":true,\"backward\":[{}]}") "ranges is true"
#guard mentions (json "{\"split\":[0,0],\"backward\":[{}]}") "give one of"
#guard mentions (json "{\"backward\":[{},{}]}") "one entry per claim"
#guard mentions (json "{\"backward\":[{\"neurons\":[[1,0]],\"slopes\":[[0,0]]}]}") "increasing"
#guard mentions (json "{\"backward\":[{\"neurons\":[[0]]}]}") "neurons and slopes"
#guard mentions (json "{\"backward\":[{\"neurons\":[[0]],\"slopes\":[[]]}]}") "slopes[0]"

end Englib.Tests.ReluProofBackward
