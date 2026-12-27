/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.GraphFast.Defs
public import Englib.Core.NeuralNet.Onnx.Defs
public import Englib.Core.NeuralNet.Vnnlib.Defs

/-!
# VNN-LIB properties of networks from ONNX files: definitions

The definitions of `Englib.Core.NeuralNet.GraphVnnlib` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace GraphVnnlib

open Farkas (Key AnyClaim)
open Vnnlib (Term Formula Atom conj mkClaim)
open GraphProof (IRows State Tree exactA)
open Onnx (Part graphOf total)

/-- A property of one or several networks: `X_i` of its formulas is entry `i` of the vector of all
the inputs, and `Y_j` entry `j` of the values that the property names (`Onnx.namedR`). -/
structure Problem where
  /-- The number of inputs, of all the networks together. -/
  n : Nat
  /-- The networks. -/
  parts : List Part
  /-- The assertions. -/
  asserts : List Formula
  deriving Inhabited

/-- The number of values that the property names. -/
def Problem.m (P : Problem) : Nat := total (P.parts.flatMap (·.outs))

/-- The property names nodes that exist. -/
def Problem.ok (P : Problem) : Bool :=
  P.parts.all fun p => p.outs.all fun q => decide (q.1 ≤ p.ops.size)

/-! ### Inputs that are equal

An assertion `X_i = X_j` (two networks that read the same input) is used by reading one entry in
place of the other: the bounds then see that both networks depend on the same number. -/

/-- The pairs of inputs that a formula says are equal. -/
def eqPairs : Formula → List (Nat × Nat)
  | .and (.le (.inp i) (.inp j)) (.le (.inp k) (.inp l)) => if i = l ∧ j = k then [(i, j)] else []
  | .and f g => eqPairs f ++ eqPairs g
  | _ => []

/-- One pair more: the greater index is replaced by the lower one, unless it already is by
another. -/
def linkOne (n : Nat) (L : Array Nat) (p : Nat × Nat) : Array Nat :=
  let lo := min p.1 p.2
  let hi := max p.1 p.2
  if hi < n ∧ L.getD hi hi = hi then L.setIfInBounds hi lo else L

/-- For each input, the input to read in its place. -/
def aliases (n : Nat) (ps : List (Nat × Nat)) : Array Nat :=
  let L := ps.foldl (linkOne n) (Array.range n)
  (List.range n).foldl (fun R k => R.setIfInBounds k (R.getD (L.getD k k) (L.getD k k))) L

/-- A term with inputs read in place of others. -/
def substT (R : Array Nat) : Term → Term
  | .num q => .num q
  | .inp i => .inp (R.getD i i)
  | .out j => .out j
  | .add s t => .add (substT R s) (substT R t)
  | .neg s => .neg (substT R s)
  | .mul s t => .mul (substT R s) (substT R t)
  | .div s t => .div (substT R s) (substT R t)

/-- A formula with inputs read in place of others. -/
def substF (R : Array Nat) : Formula → Formula
  | .tru => .tru
  | .fls => .fls
  | .le s t => .le (substT R s) (substT R t)
  | .lt s t => .lt (substT R s) (substT R t)
  | .and f g => .and (substF R f) (substF R g)
  | .or f g => .or (substF R f) (substF R g)

/-- A network that reads inputs in place of others. -/
def substP (R : Array Nat) (p : Part) : Part := { p with ins := p.ins.map fun i => R.getD i i }

/-- An input that is read in place of another is read in place of itself. -/
def closed (n : Nat) (R : Array Nat) : Bool :=
  (List.range n).all fun k => R.getD (R.getD k k) (R.getD k k) == R.getD k k

/-- The inputs that nothing reads any more, set to 0. -/
def pinned (n : Nat) (R : Array Nat) : List Formula :=
  (List.range n).flatMap fun k =>
    if R.getD k k = k then [] else [.le (.inp k) (.num 0), .le (.num 0) (.inp k)]

/-- The networks and the assertions, with one input read in place of each group of equal ones; the
others are 0. -/
def Problem.reduce (P : Problem) : Problem :=
  let R := aliases P.n (eqPairs (conj P.asserts))
  if R = Array.range P.n ∨ closed P.n R = false then P
  else { P with
    parts := P.parts.map (substP R), asserts := P.asserts.map (substF R) ++ pinned P.n R }

/-! ### The box of a disjunct -/

/-- Bounds of the inputs, from below and from above; `none` where none is known. -/
abbrev Bds := Array (Option Rat) × Array (Option Rat)

/-- A bound from above of the term `w x_j`, if there is one. -/
def termHi (B : Bds) (p : Key × Rat) : Option Rat :=
  if 0 < p.2 then (B.2.getD p.1.2 none).map (p.2 * ·)
  else if p.2 < 0 then (B.1.getD p.1.2 none).map (p.2 * ·)
  else some 0

/-- One more bound from below. -/
def raise (B : Bds) (j : Nat) (v : Rat) : Bds :=
  (B.1.modify j fun o => some (o.elim v (max v)), B.2)

/-- One more bound from above. -/
def lower (B : Bds) (j : Nat) (v : Rat) : Bds :=
  (B.1, B.2.modify j fun o => some (o.elim v (min v)))

/-- The bound of one input `x_j` that `0 ≤ Σ w x + k` gives, from its term `w x_j` with the bound
`h` (`termHi`), the sum `s` of all such bounds, and the number `free` of the terms without one. -/
def tightenOne (k s : Rat) (free : Nat) (B : Bds) (u : (Key × Rat) × Option Rat) : Bds :=
  let rest : Option Rat := match u.2 with
    | some h => if free = 0 then some (s - h) else none
    | none => if free = 1 then some s else none
  match rest with
  | none => B
  | some r =>
    let v := (-k - r) / u.fst.snd
    if 0 < u.fst.snd then raise B u.fst.fst.snd v
    else if u.fst.snd < 0 then lower B u.fst.fst.snd v else B

/-- What an atom on the inputs, `0 ≤ Σ w_j x_j + k`, says of each of them, given bounds of the
others. -/
def tighten (B : Bds) (a : Atom) : Bds :=
  let us := a.f.coef.map fun p => (p, termHi B p)
  let s := (us.map fun u => u.2.getD 0).sum
  let free := (us.filter fun u => u.2.isNone).length
  us.foldl (tightenOne a.f.const s free) B

/-- The times that the atoms on several inputs are read, for bounds that come from each other. A
limit of the program: more would only narrow the box. -/
def passes : Nat := 3

/-- The bounds that the atoms of a disjunct on the inputs alone give. -/
def bounds (n : Nat) (c : List Atom) : Bds :=
  let on := c.filter (·.onInputs)
  let more := on.filter (·.f.coef.length != 1)
  let B := on.foldl tighten (Array.replicate n none, Array.replicate n none)
  if more.isEmpty then B else (List.range passes).foldl (fun B _ => more.foldl tighten B) B

/-- The atoms that are not bounds of one input, negated: `a · x + c · y ≤ d`. Each input of the box
must meet one of them (`0 ≤ −1`, which is false, when there is none). -/
def claimsOf (n m : Nat) (c : List Atom) : Option (List AnyClaim) := do
  let cls ← (c.filter fun a => !(a.onInputs && a.f.coef.length == 1)).mapM (mkClaim n m)
  return if cls.isEmpty then [{ c := [], d := -1 }] else cls

/-- **A disjunct as a query**: its box and the claims of which each input of the box must meet at
least one. `none` if an input has no bound. -/
def mkCase (ops : Array GOp) (n m : Nat) (c : List Atom) : Option GraphProof.Query := do
  let B := bounds n c
  let lo ← B.1.mapM id
  let hi ← B.2.mapM id
  return { ops, lo, hi, claims := [], any := ← claimsOf n m c }

/-- Whether the box of a query is empty. -/
def emptyBox (Q : GraphProof.Query) : Bool :=
  (Array.range Q.lo.size).any fun j => decide (at0 Q.hi j < at0 Q.lo j)

/-! ### The check -/

/-- **The check of a disjunct**: its box is empty, or a proof tree shows that at least one of its
other atoms is false at each input of its box. -/
def caseOk (ops : Array GOp) (n m : Nat) (c : List Atom) (t : Option Tree) : Bool :=
  match mkCase ops n m c with
  | none => false
  | some Q => emptyBox Q || match t with
    | none => false
    | some t => GraphFast.check Q t

/-- What the checks of several queries on the same network and box share. -/
structure Shared where
  /-- Lower ends of the box. -/
  lo : Array Rat
  /-- Upper ends of the box. -/
  hi : Array Rat
  /-- The integer rows of the operations. -/
  tab : Array IRows
  /-- The rounded rows of the operations. -/
  frows : Array (Array GraphFast.FRow)
  /-- What going forward gives. -/
  root : Thunk (Option State)
  /-- The same narrowed by the quick ranges, with no slopes given. -/
  ranged : Thunk (Option GraphFast.Known)
  /-- The same narrowed by `GraphProof.ranges`, for what the quick ones do not prove. -/
  exact : Thunk (Option State)

/-- What to share for the network `ops` and a box. -/
def share (ops : Array GOp) (tab : Array IRows) (frows : Array (Array GraphFast.FRow))
    (lo hi : Array Rat) : Shared :=
  let root := Thunk.mk fun _ => GraphProof.forward exactA ops tab lo hi ops.size
  { lo, hi, tab, frows, root,
    ranged := root.map fun st => st.map (GraphFast.rangesFast exactA ops tab frows #[]),
    exact := root.map fun st => st.map (GraphProof.ranges exactA ops tab #[]) }

/-- `GraphFast.check` with what is shared (`checkShared_sound`). -/
def checkShared (S : Shared) (Q : GraphProof.Query) (t : Tree) : Bool :=
  match S.root.get with
  | none => false
  | some st => Q.ops.all (·.fits st.bs) && match t with
    | .ranges t sl =>
      if sl.isEmpty then
        ((S.ranged.get).any fun k =>
          GraphFast.todoOk Q S.tab k (GraphFast.todo exactA Q t k.st [] []) &&
            GraphFast.allParts exactA Q S.tab S.frows false t k.st) ||
        ((S.exact.get).any fun st =>
          Par.all (GraphProof.oblOk Q S.tab) (GraphProof.obls exactA Q S.tab st t))
      else GraphFast.treeOk exactA Q S.tab S.frows st (.ranges t sl)
    | t => GraphFast.treeOk exactA Q S.tab S.frows st t

/-- `caseOk` with what is shared. -/
def caseOkWith (S : Shared) (ops : Array GOp) (n m : Nat) (c : List Atom) (t : Option Tree) :
    Bool :=
  match mkCase ops n m c with
  | none => false
  | some Q => emptyBox Q || match t with
    | none => false
    | some t =>
      let S := if Q.lo = S.lo ∧ Q.hi = S.hi then S else share ops S.tab S.frows Q.lo Q.hi
      checkShared S Q t

/-- The box of a disjunct, or an empty one. -/
def boxOf (ops : Array GOp) (n m : Nat) (c : List Atom) : Array Rat × Array Rat :=
  match mkCase ops n m c with
  | some Q => (Q.lo, Q.hi)
  | none => (#[], #[])

/-- The network graph of a property. -/
def Problem.graph (P : Problem) : Array GOp :=
  ((graphOf P.n P.parts).map Onnx.Op.toG).toArray

/-- **The check of a property**, whose equal inputs are already one: a proof for each disjunct of
the assertions, in order. -/
def unsatCore (P : Problem) (ts : List (Option Tree)) : Bool :=
  match (conj P.asserts).dnf with
  | none => false
  | some D =>
    let ops := P.graph
    let b := boxOf ops P.n P.m (D.headD [])
    let S := share ops (GraphProof.tabOf ops) (GraphFast.frowsOf ops) b.1 b.2
    P.ok && GraphProof.wellFormed ops && D.length == ts.length &&
      (D.zip ts).all fun p => caseOkWith S ops P.n P.m p.1 p.2

/-- **The check of a property.** -/
def unsatB (P : Problem) (ts : List (Option Tree)) : Bool := unsatCore P.reduce ts

end GraphVnnlib

end NeuralNet

end Englib
