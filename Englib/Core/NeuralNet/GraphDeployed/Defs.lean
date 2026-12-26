/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.GraphFloat.Defs
public import Englib.Core.NeuralNet.GraphFast.Defs
public import Englib.Core.NeuralNet.SoftmaxError.Defs

/-!
# Properties of network graphs as run in floating point: definitions

The definitions of `Englib.Core.NeuralNet.GraphDeployed` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace GraphProof

/-- Bounds on the rounding errors of an operation whose exact results are rounded one by one, on the
grid. -/
def roundErr (P : Prec) (bs : Boxes) (op : GOp) : Array Int :=
  let b := op.box bs
  Array.zipWith (fun lo hi => up gridBits (addErr P (amax lo hi))) b.1 b.2

/-- Bounds on the rounding errors of the output of an operation that is not affine, for inputs in
the boxes: those of `GOp.boxF` (`addErr`, `leakyErr`), on the grid. Nothing for the exact
operations, nor for the smooth ones, known by their box. -/
def errF (P : Prec) (bs : Boxes) : GOp → Array Int
  | .leaky s a =>
    if leakyExact a then #[] else (nodeB bs s).1.map fun lo => up gridBits (leakyErr P a lo)
  | .add a b =>
    let p := nodeB bs a
    let q := nodeB bs b
    (Array.range p.1.size).map fun j =>
      up gridBits (addErr P (amax (at0 p.1 j + at0 q.1 j) (at0 p.2 j + at0 q.2 j)))
  | .mul a b => roundErr P bs (.mul a b)
  | .square s => roundErr P bs (.square s)
  | _ => #[]

/-- A bound on the error of a library function of declared accuracy `c`, its exact value at most 1
in size, with the rounding of the output. -/
def libErr1 (P : Prec) (c : Rat) : Rat :=
  let e := libErr P.acc c 1
  e + outErr P (1 + e)

/-- Lines around the values of a library function of declared accuracy `c`, from those of the exact
one, where its result cannot overflow. -/
def libLines (P : Prec) (r : SmoothLine.Lines) : Option Rat → Option SmoothLine.Lines
  | none => none
  | some c =>
    if 0 ≤ c ∧ 0 ≤ P.acc.u ∧ 0 ≤ P.acc.eta ∧ outOk P (1 + libErr P.acc c 1) = true then
      some (r.widen (libErr1 P c))
    else none

/-- Lines around the library's exponential of declared accuracy `c` for `z ≤ u`, from those of the
exact one, where it cannot overflow. -/
def expLinesF (P : Prec) (l u : Rat) : Option Rat → Option SmoothLine.Lines
  | none => none
  | some c =>
    if expOkO P c l u then
      some ((SmoothLine.expLines l u).widen
        (libErr P.acc c (expUp u) + outErr P (expTop P.acc c u)))
    else none

/-- Lines around the reciprocal as run, rounded as an entry of a sum, for an input in `[l, u]`,
which leaves out 0. -/
def recipLinesF (P : Prec) (l u : Rat) : Option SmoothLine.Lines :=
  let M := amax (1 / u) (1 / l)
  if addOk P M then (SmoothLine.recipLines l u).map (·.widen (addErr P M)) else none

/-- Bounds on the errors of the entries of a softmax of `m` inputs in the box `[l, u]`, in rows of
`n` entries, against the exact softmax of the same inputs, on the grid: `SoftmaxError.total` for
each row. Nothing where its conditions fail, or for a softmax that does not subtract the largest
input. -/
def softErrs (P : Prec) (L : Lib) (n : Nat) (l u : Array Rat) : Array Int :=
  match L.exp with
  | none => #[]
  | some c =>
    let W := (Array.range (l.size / n)).map fun k =>
      SoftmaxError.width (rowAt n l k).toList (rowAt n u k).toList
    if L.shift && W.all (SoftmaxError.ok P c · n) then
      let e := W.map fun w => up gridBits (SoftmaxError.total P c w n)
      (Array.range l.size).map fun j => e.getD (j / n) 0
    else #[]

/-- The box of a softmax as run and its errors: the box of `GOp.boxF`, cut by the exact one widened
by the errors where they are bounded. -/
def softStep (P : Prec) (L : Lib) (bs : Boxes) (s : Nat) (op : GOp) :
    (Array Rat × Array Rat) × Array Int :=
  let lu := nodeB bs s
  let b := op.boxF P L bs
  let E := softErrs P L (softLen lu.1.size op) lu.1 lu.2
  if E.isEmpty then (b, E)
  else
    let x := op.box bs
    ((Array.zipWith max b.1 (Array.zipWith (fun q e => q - ofGrid e) x.1 E),
      Array.zipWith min b.2 (Array.zipWith (fun q e => q + ofGrid e) x.2 E)), E)

/-- **The arithmetic of a network run in floating point** with the precisions `P` and the library
`L`: for an affine map, the bounds of `affineBounds` widened by the rounding error of each row
(`rowErrA`, for its bound of `|b| + Σ |w_j x_j|`); for the others, `GOp.boxF` and `errF`. The lines
are those of a reciprocal, and of a sigmoid, a tanh, an exponential, a sine or a cosine of declared
accuracy; a sigmoid computed from the exponential has its box only. A softmax has the errors of
`softErrs`. -/
def arithF (P : Prec) (L : Lib) : Arith where
  step T bs op :=
    match op with
    | .affine s _ b =>
      let r := affineBounds T b (nodeB bs s).1 (nodeB bs s).2
      let n (i : Nat) : Nat := (T.rows.getD i #[]).size
      if (List.range r.size).all fun i => rowOkA P (n i) (ofGrid (r.getD i default).2.2) then
        let e := r.mapIdx fun i q => up gridBits (rowErrA P (n i) (ofGrid q.2.2))
        some ((Array.zipWith (fun q e => ofGrid (q.1 - e)) r e,
          Array.zipWith (fun q e => ofGrid (q.2.1 + e)) r e), e)
      else none
    | .softmax s | .softrows s _ => if op.okF P L bs then some (softStep P L bs s op) else none
    | op => if op.okF P L bs then some (op.boxF P L bs, errF P bs op) else none
  line
    | .sigmoid _, l, u => libLines P (SmoothLine.sigLines l u) L.sigmoid
    | .tanh _, l, u => libLines P (SmoothLine.tanhLines l u) L.tanh
    | .exp _, l, u => expLinesF P l u L.exp
    | .recip _, l, u => recipLinesF P l u
    | .sin _, l, u => libLines P (SmoothLine.sinLines l u) L.sin
    | .cos _, l, u => libLines P (SmoothLine.cosLines l u) L.cos
    | _, _, _ => none

/-- **The check** for the network as run in floating point. -/
def checkF (P : Prec) (L : Lib) (Q : Query) (t : Tree) : Bool :=
  GraphFast.checkWith (arithF P L) Q t

end GraphProof

end NeuralNet

end Englib
