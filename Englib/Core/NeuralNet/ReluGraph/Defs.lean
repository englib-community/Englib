/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.GraphVnnlib.Defs

/-!
# Proofs of dense ReLU networks, checked as those of a graph: definitions

The definitions of `Englib.Core.NeuralNet.ReluGraph` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace ReluGraph

open Farkas (Query Extra AnyClaim PTree Slopes)
open GraphProof (Tree exactA tabOf wellFormed)

/-! ### The network -/

/-- A row of weights as pairs of an index and a weight that is not 0. -/
def sparse (row : List Rat) : Array (Nat × Rat) :=
  ((row.zipIdx.map fun p => (p.2, p.1)).filter fun p => p.2 != 0).toArray

/-- The affine map of a layer, from node `i`. -/
def affineOp (i : Nat) (L : Layer) : GOp := .affine i (L.W.map sparse).toArray L.b.toArray

/-- The operations of layers that read node `i`: the affine map of layer `ℓ` gives node
`i + 2 ℓ + 1`, and its ReLU node `i + 2 ℓ + 2`. So node `k` of the graph is what the variables
`(k, ·)` of a `relu-proof` are (`Farkas.Key`). -/
def opsFrom : Nat → List Layer → List GOp
  | _, [] => []
  | i, [L] => [affineOp i L]
  | i, L :: Ls => affineOp i L :: .relu (i + 1) :: opsFrom (i + 2) Ls

/-! ### The proof -/

/-- The slopes of the hidden layers, for `n` operations. -/
def slopesOf (n : Nat) (sl : Slopes) : Array (List (Nat × Rat)) :=
  if sl.isEmpty then #[]
  else (Array.range n).map fun i => if i % 2 = 1 then sl.getD (i / 2) [] else []

/-- A proof tree with backward bounds, for a graph of `n` operations; `none` if it has multipliers
of single facts. -/
def treeOf (n : Nat) : PTree → Option Tree
  | .back bs => some (.leaf (bs.map fun b =>
      { slopes := slopesOf n b.slopes, weights := b.any ++ b.con }))
  | .split k v t0 t1 => do return .split k.1 k.2 v (← treeOf n t0) (← treeOf n t1)
  | .ranges t => do return .ranges (← treeOf n t)
  | .leaf _ | .leaves _ | .lemma _ _ _ _ _ => none

/-- An input constraint `a · x ≤ b`, broken: `−a · x < −b`. -/
def broken (a : List Rat) (b : Rat) : AnyClaim :=
  { a := a.map (- ·), c := [], d := -b, strict := true }

/-- The query for the graph `ops`. With claims of which one must hold, an input constraint becomes
one more of them: that it is broken. `none` for input constraints with other claims. -/
def queryOf (ops : Array GOp) (Q : Query) (X : Extra) : Option GraphProof.Query :=
  if X.any.isEmpty then
    if X.A.isEmpty then
      some { ops, lo := Q.lo.toArray, hi := Q.hi.toArray, claims := Farkas.claims Q X }
    else none
  else some { ops, lo := Q.lo.toArray, hi := Q.hi.toArray, claims := [],
              any := X.any ++ List.zipWith broken X.A X.b }

/-! ### The checks -/

/-- The check of a `relu-proof` as that of a graph, with many bounds in each sweep; `false` also for
what it does not take. -/
def quick (Q : Query) (X : Extra) (t : PTree) : Bool :=
  let ops := opsFrom 0 Q.net
  match treeOf ops.length t with
  | none => false
  | some t => match queryOf ops.toArray Q X with
    | none => false
    | some q => !Q.net.isEmpty && GraphFast.check q t

/-- **The check of a `relu-proof`**: the quick one, or `Farkas.check`, so that nothing is refused
for the speed. -/
def check (Q : Query) (X : Extra) (t : PTree) : Bool :=
  quick Q X t || Farkas.check (Farkas.prep Q X) t

/-- What a disjunct asks to check: nothing if its box is empty; `none` for what the quick check does
not take. -/
def jobOf (ops : Array GOp) (net : List Layer) (n m : Nat) (c : List Vnnlib.Atom)
    (t : Option PTree) : Option (Option GraphFast.Job) :=
  match Vnnlib.mkCase net n m c with
  | none => none
  | some (Q, X) =>
    if Vnnlib.emptyBox Q then some none
    else match t.bind (treeOf ops.size), queryOf ops Q X with
      | some t, some q => some (some (q, t))
      | _, _ => none

/-- The check of a VNN-LIB property as that of a graph: the disjuncts with the same box share the
ranges of the neurons. -/
def unsatQuick (net : List Layer) (n m : Nat) (fs : List Vnnlib.Formula)
    (ts : List (Option PTree)) : Bool :=
  match (Vnnlib.conj fs).dnf with
  | none => false
  | some D =>
    let ops := (opsFrom 0 net).toArray
    let js := (D.zip ts).map fun p => jobOf ops net n m p.1 p.2
    !net.isEmpty && D.length == ts.length && js.all (·.isSome) && wellFormed ops &&
      let tab := tabOf ops
      let frows := GraphFast.frowsOf ops
      (GraphVnnlib.byBox D.length (js.filterMap fun j => j.join)).all
        (GraphFast.jobsOk exactA ops tab frows (GraphFast.twinsOf ops []))

/-- **The check of a VNN-LIB property** of a dense ReLU network: the quick one, or
`Vnnlib.unsatB`. -/
def unsatB (net : List Layer) (n m : Nat) (fs : List Vnnlib.Formula)
    (ts : List (Option PTree)) : Bool :=
  unsatQuick net n m fs ts || Vnnlib.unsatB net n m fs ts

end ReluGraph

end NeuralNet

end Englib
