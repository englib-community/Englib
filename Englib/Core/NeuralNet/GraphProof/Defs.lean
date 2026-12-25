/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Farkas.Defs
public import Englib.Core.NeuralNet.Graph.Defs

/-!
# Properties of network graphs proved by case splits and backward bounds: definitions

The definitions of `Englib.Core.NeuralNet.GraphProof` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace GraphProof

open Farkas (AnyClaim slopeBits)

/-- The boxes of the nodes: node 0 is the input. -/
abbrev Boxes := Array (Array Rat × Array Rat)

/-- A linear form in the values of the nodes: the coefficients of each node's entries. -/
abbrev Table := Array (Array Rat)

/-! ### One operation back -/

/-- A slope rounded to a multiple of `2^(−slopeBits)`, so that numbers stay short from operation to
operation. Any value gives true bounds. -/
def roundSlope (q : Rat) : Rat := ((q * 2 ^ slopeBits).floor : Rat) / 2 ^ slopeBits

/-- The greatest `k` with `d z + k ≤ A f(z)` for every `z` of `[l, u]`, with `f` the leaky ReLU of
slope `a` (the ReLU for `a = 0`): the difference is linear on each side of 0, so it is least at an
end or at 0. -/
def leakyConst (a A d l u : Rat) : Rat :=
  let e := min (A * leakyR a l - d * l) (A * leakyR a u - d * u)
  if l < 0 ∧ 0 < u then min 0 e else e

/-- The slope of an entry when none is given: exact where the function is linear; else the chord
over `[l, u]` where it bounds `A f` from below, or the line of one of the two sides, the longer
one. -/
def leakySlope (a A l u : Rat) : Rat :=
  if 0 ≤ l then A
  else if u ≤ 0 then A * a
  else if (0 ≤ A) = (a ≤ 1) then (if -l < u then A else A * a)
  else A * ((u - a * l) / (u - l))

/-- The slope of entry `j`, from the head of the list if it is there, and the rest of the list. -/
def pick (a A l u : Rat) (j : Nat) : List (Nat × Rat) → Rat × List (Nat × Rat)
  | [] => (leakySlope a A l u, [])
  | p :: ps => if p.1 = j then (p.2, ps) else (leakySlope a A l u, p :: ps)

/-- `x` with `v` added to entry `j` (unchanged if there is none). -/
def bump (x : Array Rat) (j : Nat) (v : Rat) : Array Rat := x.modify j (· + v)

/-- An affine map with its weights as integers over a common denominator: sums of integers are
quicker than those of fractions. -/
structure IRows where
  /-- The common denominator. -/
  den : Nat := 1
  /-- The rows, as integers over it. -/
  rows : Array (Array (Nat × Int)) := #[]
  deriving Inhabited

/-- The rows of an affine map over a common denominator (nothing for the other operations). -/
def intRows : GOp → IRows
  | .affine _ rows _ =>
    let D := rows.foldl (fun D row => row.foldl (fun D p => D.lcm p.2.den) D) 1
    ⟨D, rows.map fun row => row.map fun p => (p.1, Farkas.overDen D p.2)⟩
  | _ => {}

/-- The integer rows of every operation. -/
def tabOf (ops : Array GOp) : Array IRows := ops.map intRows

/-- `acc + d · row` for a sparse row of integers. -/
def rowAdd (d : Int) (row : Array (Nat × Int)) (acc : Array Int) : Array Int :=
  row.foldl (fun acc p => acc.modify p.1 (· + d * p.2)) acc

/-- The part of `Σ A_i y_i` from output `i` that comes from the inputs of an affine map, the `A_i`
integers. -/
def affineRows (R : Array (Array (Nat × Int))) : Nat → List Int → Array Int → Array Int
  | _, [], acc => acc
  | i, A :: As, acc => affineRows R (i + 1) As (if A = 0 then acc else rowAdd A (R.getD i #[]) acc)

/-- `Σ A_i b_i` from output `i`, over the outputs that exist (`n` rows). -/
def affineConst (b : Array Rat) (n : Nat) : Nat → List Rat → Rat
  | _, [] => 0
  | i, A :: As => (if i < n then A * at0 b i else 0) + affineConst b n (i + 1) As

/-- An affine map back: `Σ A_i y_i` as a constant added to `c`, and coefficients of an input of `m`
entries. -/
def affineBack (T : IRows) (b : Array Rat) (A : Array Rat) (c : Rat) (m : Nat) :
    Rat × Array Rat :=
  let n := min T.rows.size b.size
  let As := A.toList.take n
  let q := As.foldl (fun D w => D.lcm w.den) 1
  let u : Rat := 1 / (q * T.den : Nat)
  (c + affineConst b n 0 As,
    (affineRows T.rows 0 (As.map (Farkas.overDen q)) (Array.replicate m 0)).map
      fun a : Int => if a = 0 then 0 else (a : Rat) * u)

/-- A slope that needs no constant, where the function is linear over `[l, u]`: `A` rounded down
when `l ≥ 0`, and 0 for a ReLU that is off. -/
def quickSlope (a A l u : Rat) : Option Rat :=
  if 0 ≤ l then some (roundSlope A) else if u ≤ 0 ∧ a = 0 then some 0 else none

/-- Whether the next slope given is for entry `j`. -/
def isGiven (j : Nat) : List (Nat × Rat) → Bool
  | [] => false
  | p :: _ => p.1 == j

/-- A leaky ReLU back, from entry `j`, over an input in the box `[l, u]`. -/
def leakyBack (a : Rat) (l u : Array Rat) :
    Nat → List Rat → List (Nat × Rat) → Rat → Array Rat → Rat × Array Rat
  | _, [], _, c, acc => (c, acc)
  | j, A :: As, ps, c, acc =>
    if A = 0 ∧ ps = [] then leakyBack a l u (j + 1) As [] c acc
    else if j < l.size then
      match if isGiven j ps then none else quickSlope a A (at0 l j) (at0 u j) with
      | some d => leakyBack a l u (j + 1) As ps c (if d = 0 then acc else bump acc j d)
      | none =>
        let dp := pick a A (at0 l j) (at0 u j) j ps
        let d := roundSlope dp.1
        leakyBack a l u (j + 1) As dp.2 (c + leakyConst a A d (at0 l j) (at0 u j)) (bump acc j d)
    else leakyBack a l u (j + 1) As ps c acc

/-- The index of a group with the greatest lower end. -/
def argLow (l : Array Rat) (g : Array Nat) : Nat :=
  g.foldl (fun m k => if at0 l m < at0 l k then k else m) (g.getD 0 0)

/-- The least value of `w x_j` over the box. -/
def lowAt (l u : Array Rat) (j : Nat) (w : Rat) : Rat := if 0 ≤ w then w * at0 l j else w * at0 u j

/-- Weights `w_j` for a line above a maximum, `max x ≤ Σ w_j x_j + k`: the entries are taken in
turn, and each new one is joined to the maximum `m` of those before, in `[L, U]`, by the chord of
`max(0, x − m)`. Any weights give true bounds. -/
def maxWeights (l u : Array Rat) : List Nat → Rat → Rat → List (Nat × Rat) → List (Nat × Rat)
  | [], _, _, ws => ws
  | j :: js, L, U, ws =>
    let lo := at0 l j
    let hi := at0 u j
    if U ≤ lo then maxWeights l u js lo hi ((j, 1) :: ws.map fun p => (p.1, 0))
    else if hi ≤ L then maxWeights l u js L U ((j, 0) :: ws)
    else
      let s := (hi - L) / ((hi - L) - (lo - U))
      maxWeights l u js (max L lo) (max U hi) ((j, s) :: ws.map fun p => (p.1, (1 - s) * p.2))

/-- The greatest `k` that a term by term bound gives with `Σ d_j x_j + k ≤ A max x` over the box:
the maximum is one of the entries, so `k` is the least over them. -/
def maxConst (l u : Array Rat) (A : Rat) (ds : List (Nat × Rat)) : Rat :=
  let T := (ds.map fun p => lowAt l u p.1 (-p.2)).sum
  let v (p : Nat × Rat) := T - lowAt l u p.1 (-p.2) + lowAt l u p.1 (A - p.2)
  match ds with
  | [] => 0
  | p :: ps => ps.foldl (fun m q => min m (v q)) (v p)

/-- The entries of a group with their slopes, `A` times the weights of `maxWeights`, rounded. -/
def maxLine (l u : Array Rat) (A : Rat) : List Nat → List (Nat × Rat)
  | [] => []
  | i :: is => (maxWeights l u is (at0 l i) (at0 u i) [(i, 1)]).map
      fun p => (p.1, roundSlope (A * p.2))

/-- The factor given for output `k` of a pooling, from the head of the list (1 if none), and the
rest. -/
def pickFactor (k : Nat) : List (Nat × Rat) → Rat × List (Nat × Rat)
  | [] => (1, [])
  | p :: ps => if p.1 = k then (p.2, ps) else (1, p :: ps)

/-- A max pooling back, from output `k`: an output with a coefficient at least 0 is at least any
entry of its group; with one below 0 it is an entry that dominates the others, or it lies below the
line of `maxWeights` times a factor: 1, or the one given for output `k` (0 gives the box of the
maximum). -/
def maxBack (l u : Array Rat) (groups : Array (Array Nat)) :
    Nat → List Rat → List (Nat × Rat) → Rat → Array Rat → Rat × Array Rat
  | _, [], _, c, acc => (c, acc)
  | k, A :: As, ps, c, acc =>
    let g := groups.getD k #[]
    let fp := pickFactor k ps
    if A = 0 ∨ ¬ k < groups.size then maxBack l u groups (k + 1) As fp.2 c acc
    else
      let j := argLow l g
      if g.contains j &&
          (decide (0 ≤ A) || g.all fun i => i == j || decide (at0 u i ≤ at0 l j)) then
        maxBack l u groups (k + 1) As fp.2 c (bump acc j A)
      else
        let ds := maxLine l u (A * fp.1) g.toList
        -- the weights are for the entries of the group, or the box of the maximum is used
        if ds.map (·.1) = g.toList.reverse ∧ ds ≠ [] then
          maxBack l u groups (k + 1) As fp.2 (c + maxConst l u A ds)
            (ds.foldl (fun acc p => bump acc p.1 p.2) acc)
        else maxBack l u groups (k + 1) As fp.2 (c + min (A * gmax l g) (A * gmax u g)) acc

/-- The least value of `Σ A_j y_j` over a box, from entry `j`. -/
def boxLow (l u : Array Rat) : Nat → List Rat → Rat
  | _, [] => 0
  | j, A :: As => (if 0 ≤ A then A * at0 l j else A * at0 u j) + boxLow l u (j + 1) As

/-- `x + y`, the shorter one extended by zeros. -/
def addArr (x y : Array Rat) : Array Rat :=
  if x.isEmpty then y
  else (Array.range (max x.size y.size)).map fun j => at0 x j + at0 y j

/-- `v` added to the coefficients of node `s`. -/
def addTo (T : Table) (s : Nat) (v : Array Rat) : Table := T.modify s (addArr · v)

/-- As many zeros as node `s` has entries. -/
def zerosOf (bs : Boxes) (s : Nat) : Array Rat := Array.replicate (nodeB bs s).1.size 0

/-- **One operation back**: the coefficients `A` of its output `i` become a constant and
coefficients of the nodes that it reads. The smooth operations use the box of their output. -/
def opBack (tab : Array IRows) (bs : Boxes) (sl : Array (List (Nat × Rat))) (i : Nat)
    (op : GOp) (A : Array Rat)
    (c : Rat) (T : Table) : Rat × Table :=
  match op with
  | .affine s _ b =>
    let r := affineBack (tab.getD i default) b A c (nodeB bs s).1.size
    (r.1, addTo T s r.2)
  | .relu s =>
    let lu := nodeB bs s
    let r := leakyBack 0 lu.1 lu.2 0 A.toList (sl.getD i []) c (zerosOf bs s)
    (r.1, addTo T s r.2)
  | .leaky s a =>
    let lu := nodeB bs s
    let r := leakyBack a lu.1 lu.2 0 A.toList (sl.getD i []) c (zerosOf bs s)
    (r.1, addTo T s r.2)
  | .add a b => (c, addTo (addTo T a A) b A)
  | .maxpool s groups =>
    let lu := nodeB bs s
    let r := maxBack lu.1 lu.2 groups 0 A.toList (sl.getD i []) c (zerosOf bs s)
    (r.1, addTo T s r.2)
  | _ =>
    let lu := nodeB bs (i + 1)
    (c + boxLow lu.1 lu.2 0 A.toList, T)

/-- The nodes that an operation reads. -/
def reads : GOp → List Nat
  | .affine s _ _ | .relu s | .leaky s _ | .maxpool s _ | .sigmoid s | .tanh s | .softmax s => [s]
  | .add a b => [a, b]

/-- Every operation reads nodes before its own: operation `i` gives node `i + 1`. -/
def wellFormed (ops : Array GOp) : Bool :=
  (List.range ops.size).all fun i => (reads (ops.getD i default)).all fun s => decide (s ≤ i)

/-- Back through the operations `n − 1, …, 0`, then over the box of the input: a lower bound of `c`
plus the form `T`. -/
def goBack (ops : Array GOp) (tab : Array IRows) (bs : Boxes) (sl : Array (List (Nat × Rat))) :
    Nat → Rat → Table → Rat
  | 0, c, T => c + boxLow (nodeB bs 0).1 (nodeB bs 0).2 0 (T.getD 0 #[]).toList
  | i + 1, c, T =>
    let A := T.getD (i + 1) #[]
    if A.isEmpty then goBack ops tab bs sl i c T
    else
      let r := opBack tab bs sl i (ops.getD i default) A c (T.setIfInBounds (i + 1) #[])
      goBack ops tab bs sl i r.1 r.2

/-- A lower bound of `c + C · (node i) + e · (input)`. -/
def nodeLow (ops : Array GOp) (tab : Array IRows) (bs : Boxes) (sl : Array (List (Nat × Rat)))
    (i : Nat) (c : Rat) (C e : Array Rat) : Rat :=
  goBack ops tab bs sl i c (addTo (addTo (Array.replicate (i + 1) #[]) i C) 0 e)

/-! ### Narrower boxes -/

/-- The interval of entry `j` of node `i` cut by `[p.1, p.2]`. -/
def narrow (bs : Boxes) (i j : Nat) (p : Rat × Rat) : Boxes :=
  bs.modify i fun lu => (lu.1.modify j (max p.1), lu.2.modify j (min p.2))

/-- The coefficients of one entry `j`, times `s`. -/
def unitArr (j : Nat) (s : Rat) : Array Rat := (Array.replicate (j + 1) 0).setIfInBounds j s

/-- Bounds of entry `j` of node `i` by going back, rounded outward. -/
def entryRange (ops : Array GOp) (tab : Array IRows) (bs : Boxes) (i j : Nat) : Rat × Rat :=
  (Float.downQ (nodeLow ops tab bs #[] i 0 (unitArr j 1) #[]),
    Float.upQ (-nodeLow ops tab bs #[] i 0 (unitArr j (-1)) #[]))

/-- The box of node `i` with the intervals of its entries `js` narrowed by going back. -/
def narrowNode (ops : Array GOp) (tab : Array IRows) (bs : Boxes) (i : Nat) (js : List Nat) :
    Boxes :=
  (Par.map Farkas.rangeChunk (fun j => (j, entryRange ops tab bs i j)) js).foldl
    (fun bs q => narrow bs i q.1 q.2) bs

/-- The entries of node `i` whose range matters: those of unknown sign that a ReLU reads, and all
those that another function reads. -/
def wanted (ops : Array GOp) (bs : Boxes) (i : Nat) : List Nat :=
  let lu := nodeB bs i
  let uses (p : GOp → Bool) := ops.any p
  if uses fun | .maxpool s _ | .sigmoid s | .tanh s | .softmax s => s == i | _ => false then
    List.range lu.1.size
  else if uses fun | .relu s | .leaky s _ => s == i | _ => false then
    (List.range lu.1.size).filter fun j => decide (at0 lu.1 j < 0) && decide (0 < at0 lu.2 j)
  else []

/-- The boxes with that of node `i + 1` cut by the one that operation `i` gives from the boxes
before it. -/
def again (ops : Array GOp) (bs : Boxes) (i : Nat) : Boxes :=
  let b := (ops.getD i default).box bs
  bs.modify (i + 1) fun lu => (Array.zipWith max lu.1 b.1, Array.zipWith min lu.2 b.2)

/-- **The boxes narrowed node by node**: by the operation again, from the narrower boxes before it,
then by going back. -/
def ranges (ops : Array GOp) (tab : Array IRows) (bs : Boxes) : Boxes :=
  (List.range ops.size).foldl (fun bs i =>
    let bs := again ops bs i
    match ops.getD i default with
    | .affine _ _ _ | .add _ _ => narrowNode ops tab bs (i + 1) (wanted ops bs (i + 1))
    | _ => bs) bs

/-! ### The proof -/

/-- A query: the network, the input box and the claims on its output: `claims`, pairs `(c, d)` with
`c · y ≤ d`, all to hold; or, if it is not empty, `any`, of which at least one must hold. -/
structure Query where
  /-- The operations. -/
  ops : Array GOp
  /-- Lower ends of the input box. -/
  lo : Array Rat
  /-- Upper ends of the input box. -/
  hi : Array Rat
  /-- The claims that must all hold. -/
  claims : List (List Rat × Rat)
  /-- If not empty, the claims of which at least one must hold, in place of `claims`. -/
  any : List AnyClaim := []

/-- What a leaf gives for a claim. -/
structure Leaf where
  /-- For each operation, slopes of its entries, in increasing order of the entries. -/
  slopes : Array (List (Nat × Rat)) := #[]
  /-- The weights of the claims of `any` (at least 0). -/
  weights : List Rat := []

/-- A proof tree. -/
inductive Tree where
  /-- A leaf: a backward bound for each claim, in order (or, for `any`, the first one). -/
  | leaf (ls : List Leaf)
  /-- A case split on entry `j` of node `i`: at most `v`, then at least `v`. -/
  | split (i j : Nat) (v : Rat) (below above : Tree)
  /-- The boxes narrowed by `ranges`, for the subtree. -/
  | ranges (next : Tree)

/-- Something to check: the boxes, the claim (`none`: at least one of `any`), and the leaf. -/
abbrev Obl := Boxes × Option Nat × Leaf

/-- A lower bound of `d − c · y`. -/
def claimLow (Q : Query) (tab : Array IRows) (bs : Boxes) (L : Leaf) (c : List Rat)
    (d : Rat) : Rat :=
  nodeLow Q.ops tab bs L.slopes Q.ops.size d (c.map (- ·)).toArray #[]

/-- A lower bound of `Σ w (d − a · x − c · y)` over the claims of `any`. -/
def anyLow (Q : Query) (tab : Array IRows) (bs : Boxes) (L : Leaf) : Rat :=
  let qs := L.weights.zip Q.any
  let o := Farkas.combo (qs.map fun q => (q.1, q.2.c, q.2.d))
  let e := Farkas.combo (qs.map fun q => (q.1, q.2.a, 0))
  nodeLow Q.ops tab bs L.slopes Q.ops.size o.2 (o.1.map (- ·)).toArray (e.1.map (- ·)).toArray

/-- The check of an `Obl`. For `any`, an input that breaks every claim makes the weighted sum at
most 0, and below 0 if a claim that is not strict has a weight above 0. -/
def oblOk (Q : Query) (tab : Array IRows) (o : Obl) : Bool :=
  match o.2.1 with
  | some k => let cd := Q.claims.getD k ([], 0); decide (0 ≤ claimLow Q tab o.1 o.2.2 cd.1 cd.2)
  | none =>
    let r := anyLow Q tab o.1 o.2.2
    o.2.2.weights.all (fun w => decide (0 ≤ w)) &&
      (decide (0 < r) || (decide (0 ≤ r) &&
        (o.2.2.weights.zip Q.any).any fun q => decide (0 < q.1) && !q.2.strict))

/-- What a tree asks to check. -/
def obls (Q : Query) (tab : Array IRows) : Boxes → Tree → List Obl
  | bs, .leaf ls =>
    if Q.any.isEmpty then (List.range Q.claims.length).map fun k => (bs, some k, ls.getD k {})
    else [(bs, none, ls.getD 0 {})]
  | bs, .split i j v t0 t1 =>
    let lu := nodeB bs i
    obls Q tab (narrow bs i j (at0 lu.1 j, v)) t0 ++ obls Q tab (narrow bs i j (v, at0 lu.2 j)) t1
  | bs, .ranges t => obls Q tab (ranges Q.ops tab bs) t

/-- **The check**: the graph is well formed, every operation meets its conditions on the boxes of
interval propagation, and every leaf passes (on several cores). -/
def check (Q : Query) (t : Tree) : Bool :=
  let r := gBoxes Q.ops.toList Q.lo Q.hi
  let tab := tabOf Q.ops
  wellFormed Q.ops && r.1 && Par.all (oblOk Q tab) (obls Q tab r.2 t)

end GraphProof

end NeuralNet

end Englib
