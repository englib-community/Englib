/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.GraphFloat.Defs
public import Englib.Core.NeuralNet.GraphProof.Defs

/-!
# Properties of network graphs as run in floating point: definitions

The definitions of `Englib.Core.NeuralNet.GraphDeployed` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace GraphProof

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
  | _ => #[]

/-- **The arithmetic of a network run in floating point** with the precisions `P` and the library
`L`: for an affine map, the bounds of `affineBounds` widened by the rounding error of each row
(`rowErrA`, for its bound of `|b| + Σ |w_j x_j|`); for the others, `GOp.boxF` and `errF`. -/
def arithF (P : Prec) (L : Lib) : Arith := fun T bs op =>
  match op with
  | .affine s _ b =>
    let r := affineBounds T b (nodeB bs s).1 (nodeB bs s).2
    let n (i : Nat) : Nat := (T.rows.getD i #[]).size
    if (List.range r.size).all fun i => rowOkA P (n i) (ofGrid (r.getD i default).2.2) then
      let e := r.mapIdx fun i q => up gridBits (rowErrA P (n i) (ofGrid q.2.2))
      some ((Array.zipWith (fun q e => ofGrid (q.1 - e)) r e,
        Array.zipWith (fun q e => ofGrid (q.2.1 + e)) r e), e)
    else none
  | op => if op.okF P L bs then some (op.boxF P L bs, errF P bs op) else none

/-- **The check** for the network as run in floating point. -/
def checkF (P : Prec) (L : Lib) (Q : Query) (t : Tree) : Bool := checkWith (arithF P L) Q t

end GraphProof

end NeuralNet

end Englib
