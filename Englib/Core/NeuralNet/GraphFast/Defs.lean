/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.GraphProof.Defs
public import Englib.Core.NeuralNet.Sweep.Defs

/-!
# Properties of network graphs, many bounds at once: definitions

The definitions of `Englib.Core.NeuralNet.GraphFast` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace GraphFast

open GraphProof
open Sweep (Cell Step Lin absRow fracBits)

/-! ### Rounding to integers -/

/-- The scale of the forms that a sweep bounds, in bits. -/
def formBits : Nat := 2 * fracBits

/-- Whether a number is a multiple of `2^(−b)`. -/
def exactQ (b : Nat) (q : Rat) : Bool := (q.num * 2 ^ b) % q.den == 0

/-- What rounding the coefficient `q` of an entry down to a multiple of `2^(−b)` may cost, in units
of `2^(−b)`; `l` is the lower end of the entry. -/
def cost (b : Nat) (q l : Rat) : Int := if exactQ b q then 0 else min 0 l.floor

/-- The indices of a row. -/
structure Places where
  /-- The indices. -/
  ix : Array Nat
  /-- Above every index. -/
  top : Nat
  deriving Inhabited

/-- The weights of a row, rounded towards 0 to multiples of `2^(−fracBits)`. -/
structure Weights where
  /-- The weights, as integers over `2^fracBits` (`Sweep.encode`). -/
  ws : Array Nat
  /-- The sum of the sizes of the integers. -/
  abs : Nat
  /-- How many weights are not exact. -/
  dev : Nat
  deriving Inhabited

/-- A row of an affine map with its weights rounded to multiples of `2^(−fracBits)`. -/
structure FRow where
  /-- The indices. -/
  places : Places
  /-- The weights. -/
  weights : Weights
  deriving Inhabited

/-- The terms of a rounded row. -/
def FRow.row (r : FRow) : Sweep.Row := ⟨r.places.ix, r.weights.ws⟩

/-- The indices of a row. -/
def placesOf (row : Array (Nat × Rat)) : Places :=
  { ix := row.map (·.1), top := row.foldl (fun t p => max t (p.1 + 1)) 0 }

/-- `w · 2^b` rounded towards 0, as `Sweep.encode` holds it, and what that costs: 0 if it is exact,
else 1. Weights that are nearly 0, which training leaves in large numbers, become 0. -/
def roundOf (b : Nat) (w : Rat) : Nat × Nat :=
  let t := w.num.natAbs * 2 ^ b
  let q := t / w.den
  (if w.num < 0 && 0 < q then 2 * q + 1 else 2 * q, if q * w.den = t then 0 else 1)

/-- The weights of a row, rounded. -/
def weightsOf (row : Array (Nat × Rat)) : Weights :=
  row.foldl (fun r p =>
    let q := roundOf fracBits p.2
    { ws := r.ws.push q.1, abs := r.abs + q.1 / 2, dev := r.dev + q.2 })
    { ws := Array.mkEmpty row.size, abs := 0, dev := 0 }

/-- A row rounded. -/
def frow (row : Array (Nat × Rat)) : FRow := ⟨placesOf row, weightsOf row⟩

/-- The rows of an affine map, rounded. Rows with the same indices, or with the same weights, share
them. -/
def frowsAt (rows : Array (Array (Nat × Rat))) : Array FRow :=
  Array.zipWith FRow.mk (Share.map sameIx ixKey placesOf rows)
    (Share.map sameWs wsKey weightsOf rows)

/-- The rounded rows of every operation (nothing for those that are not affine). -/
def frowsOf (ops : Array GOp) : Array (Array FRow) :=
  ops.map fun
    | .affine _ rows _ => frowsAt rows
    | _ => #[]

/-! ### Planes below a multiple of an entry -/

/-- A linear form in the entries of the nodes, `Σ q · (entry j of node s)`, and a constant. -/
abbrev Plane := List (Nat × Nat × Rat) × Rat

/-- A plane below `A max x` over a group, less `e`, as `maxBack` finds it with the factor `f`. -/
def maxPlane (s : Nat) (l u : Array Rat) (g : Array Nat) (f e A : Rat) : Plane :=
  let j := argLow l g
  if g.contains j && (decide (0 ≤ A) || g.all fun i => i == j || decide (at0 u i ≤ at0 l j)) then
    ([(s, j, A)], -e)
  else
    let ds := maxLine l u (A * f) g.toList
    if ds.map (·.1) = g.toList.reverse ∧ ds ≠ [] then
      (ds.map fun p => (s, p.1, p.2), maxConst l u A ds - e)
    else ([], min (A * gmax l g) (A * gmax u g) - e)

/-- A plane below `A` times an output of a function of one variable between lines, as `smoothBack`
finds it with the factor `f`; `own` is the box of the output. -/
def linePlane (s : Nat) (own : Array Rat × Array Rat) (r : Option SmoothLine.Lines) (f : Rat)
    (j : Nat) (A : Rat) : Plane :=
  match r with
  | none => ([], lowAt own.1 own.2 j A)
  | some r =>
    let B := A * f
    let c := lowAt own.1 own.2 j (A - B)
    if 0 ≤ B then ([(s, j, B * r.a)], c + B * r.b) else ([(s, j, B * r.c)], c + B * r.d)

/-- A plane below `A` times an output of a softmax of rows of `n` entries, as `softBack` finds it
with the factor `f`; `e` bounds the error of the output. -/
def softPlane (s : Nat) (rows : Array (Array SoftmaxLine.Entry)) (n : Nat) (e : Rat)
    (own : Array Rat × Array Rat) (f : Rat) (j : Nat) (A : Rat) : Plane :=
  let B := A * f
  if B = 0 ∨ n = 0 then ([], lowAt own.1 own.2 j A)
  else
    let r := SoftmaxLine.plane (rows.getD (j / n) #[]) (j / n * n) (j % n) B
      (at0 own.1 j - e) (at0 own.2 j + e)
    (r.2.map fun p => (s, p.1, p.2), lowAt own.1 own.2 j (A - B) + r.1 - Float.qabs B * e)

/-- What is given for an operation: a slope, or a factor, for some keys. -/
abbrev Given := Array (Option Rat)

/-- What a list gives, for an operation with `m` outputs. -/
def givenOf (m : Nat) (ps : List (Nat × Rat)) : Given :=
  if ps.isEmpty then #[]
  else ps.foldl (fun a p => a.setIfInBounds p.1 (some p.2)) (Array.replicate (2 * m) none)

/-- What is given for a key, or `d`. -/
def pickAt (g : Given) (j : Nat) (d : Rat) : Rat := (g.getD j none).getD d

/-- The inputs of the softmax of an operation, ready for its planes. -/
def softOf (bs : Boxes) : GOp → Array (Array SoftmaxLine.Entry)
  | .softmax s => softRows (nodeB bs s).1.size (nodeB bs s).1 (nodeB bs s).2
  | .softrows s n => if n = 0 then #[] else softRows n (nodeB bs s).1 (nodeB bs s).2
  | _ => #[]

/-- **A plane below `A` times entry `j` of the output of operation `i`**, with the slopes and the
factors `g`, or those of `opBack`; `rows` is `softOf`. Of an affine map or a sum, only the box. -/
def planeOf (st : State) (i : Nat) (op : GOp) (g : Given)
    (rows : Array (Array SoftmaxLine.Entry)) (j : Nat) (A : Rat) : Plane :=
  let bs := st.bs
  let own := nodeB bs (i + 1)
  let E := st.er.getD i #[]
  let e := ofGrid (at0 E j)
  let cost := Float.qabs A * e
  let leaky (a : Rat) (s : Nat) : Plane :=
    let l := at0 (nodeB bs s).1 j
    let u := at0 (nodeB bs s).2 j
    let d := pickAt g j (leakySlope a A l u)
    ([(s, j, d)], leakyConst a A d l u - cost)
  let curve (s : Nat) : Plane :=
    linePlane s own ((st.ls.getD i #[]).getD j none) (pickAt g j 1) j A
  let soft (s n : Nat) : Plane :=
    let ok := (st.soft || !E.isEmpty) && decide (j < (nodeB bs s).1.size)
    softPlane s rows n e own (if ok then pickAt g j 0 else 0) j A
  match op with
  | .affine _ _ _ | .add _ _ => ([], lowAt own.1 own.2 j A)
  | .relu s => leaky 0 s
  | .leaky s a => leaky a s
  | .maxpool s groups =>
    if j < groups.size then
      maxPlane s (nodeB bs s).1 (nodeB bs s).2 (groups.getD j #[]) (pickAt g j 1) cost A
    else ([], lowAt own.1 own.2 j A)
  | .mul a b =>
    let l := at0 (nodeB bs a).1 j
    let u := at0 (nodeB bs a).2 j
    let m := at0 (nodeB bs b).1 j
    let v := at0 (nodeB bs b).2 j
    let p := pickAt g (2 * j) (A * ProductLine.middle m v)
    let q := pickAt g (2 * j + 1) (A * ProductLine.middle l u)
    ([(a, j, p), (b, j, q)], ProductLine.mulConst A p q l u m v - cost)
  | .square s =>
    let l := at0 (nodeB bs s).1 j
    let u := at0 (nodeB bs s).2 j
    let d := pickAt g j (2 * A * ProductLine.middle l u)
    ([(s, j, d)], ProductLine.squareConst A d l u - cost)
  | .sigmoid s | .tanh s | .exp s | .recip s | .sin s | .cos s => curve s
  | .softmax s => soft s (nodeB bs s).1.size
  | .softrows s n => soft s n

/-! ### Entries numbered in one line, each between two linear forms -/

/-- What the checker knows of a run, with each entry of the first nodes between two linear forms.
Before the entries of a node that has a twin come those of its difference from it (`Twins`). -/
structure Known where
  /-- The boxes, the errors and the lines. -/
  st : State
  /-- The number of the first entry of each node. -/
  off : Array Nat
  /-- The number of the first entry of its difference from its twin. -/
  doff : Array Nat
  /-- The box of this difference. -/
  dbox : Boxes
  /-- The forms of the entries, one node after the other. -/
  cells : Array Cell
  /-- Lower ends of the entries. -/
  lo : Array Rat

/-- At least `−2^fracBits z` for `z ≥ l`. -/
def below (l : Rat) : Nat := (up fracBits (max 0 (-l))).toNat

/-- The cell of an entry known by its box. -/
def boxCell (l u : Rat) : Cell := { c := dn fracBits l, d := dn fracBits (-u), e := below l }

/-- The cell of an entry equal to a sum of entries, with a weight 1, but for an error of `e`. -/
def sumCell (js : Array Nat) (e l : Rat) : Cell :=
  { lo := .of (js.map fun j => (j, 2 ^ fracBits)), same := true, c := dn fracBits (-e),
    d := dn fracBits (-e), e := below l, abs := js.size * 2 ^ fracBits }

/-- The number of entry `j` of node `s`. -/
def Known.at (k : Known) (s j : Nat) : Nat := k.off.getD s 0 + j

/-- The number of entry `j` of the difference of node `s` from its twin. -/
def Known.dat (k : Known) (s j : Nat) : Nat := k.doff.getD s 0 + j

/-- A plane in integers over `2^b`, over the numbers `ix` of the entries, with the lower ends
`lo`. -/
def intPlane (b : Nat) (ix : Nat → Nat → Nat) (lo : Array Rat) (p : Plane) : Lin :=
  ((p.1.map fun t => (ix t.1 t.2.1, dn b t.2.2)).toArray,
    (p.1.map fun t => cost b t.2.2 (at0 lo (ix t.1 t.2.1))).sum + dn b p.2)

/-- Whether a plane reads entries that exist, of nodes up to `i`. -/
def readsOk (bs : Boxes) (i : Nat) (p : Plane) : Bool :=
  p.1.all fun t => decide (t.1 ≤ i) && decide (t.2.1 < (nodeB bs t.1).1.size)

/-- The cell of an entry of node `i + 1` in `[l, u]`, from planes below it and below its opposite.
-/
def planeCell (k : Known) (i : Nat) (l u : Rat) (p q : Plane) : Cell :=
  if readsOk k.st.bs i p && readsOk k.st.bs i q then
    let a := intPlane fracBits k.at k.lo p
    let b := intPlane fracBits k.at k.lo q
    { lo := .of a.1, ng := .of b.1, c := a.2, d := b.2, e := below l,
      abs := max (absRow a.1) (absRow b.1) }
  else boxCell l u

/-- The cell of an entry in `[l, u]` of an affine map, from its rounded row, its bias and a bound of
its error; the input has `m` entries from number `s`, none larger than `X`. -/
def affineCell (s m X : Nat) (r : FRow) (b e l u : Rat) : Cell :=
  if r.places.top ≤ m then
    { s, lo := r.row, same := true, c := dn fracBits (b - e) - (r.weights.dev * X : Nat),
      d := dn fracBits (-b - e) - (r.weights.dev * X : Nat), e := below l, abs := r.weights.abs }
  else boxCell l u

/-- At least the size of every entry of a box. -/
def boxSize (b : Array Rat × Array Rat) : Nat :=
  max (b.1.foldl (fun m l => max m (-l).ceil.toNat) 0) (b.2.foldl (fun m u => max m u.ceil.toNat) 0)

/-- **The cells of the output of operation `i`**, from what is known of the nodes before it, with
the factors `ps`. A leaky ReLU that is linear on its interval is a multiple of its input. -/
def cellsOf (frows : Array (Array FRow)) (ps : List (Nat × Rat)) (k : Known) (i : Nat) (op : GOp) :
    Array Cell :=
  let bs := k.st.bs
  let own := nodeB bs (i + 1)
  let E := k.st.er.getD i #[]
  let entries (f : Nat → Rat → Rat → Cell) : Array Cell :=
    (Array.range own.1.size).map fun j => f j (at0 own.1 j) (at0 own.2 j)
  let g := givenOf own.1.size ps
  let rows := softOf bs op
  let plane (j : Nat) (l u : Rat) : Cell :=
    planeCell k i l u (planeOf k.st i op g rows j 1) (planeOf k.st i op g rows j (-1))
  let leaky (a : Rat) (s : Nat) : Array Cell :=
    let b := nodeB bs s
    entries fun j l u =>
      if j < b.1.size ∧ 0 ≤ at0 b.1 j then sumCell #[k.at s j] (ofGrid (at0 E j)) l
      else if at0 b.2 j ≤ 0 ∧ a = 0 then sumCell #[] (ofGrid (at0 E j)) l
      else plane j l u
  match op with
  | .affine s _ b =>
    let R := frows.getD i #[]
    let m := (nodeB bs s).1.size
    let o := k.off.getD s 0
    let X := boxSize (nodeB bs s)
    entries fun j l u =>
      if j < R.size ∧ j < b.size then
        affineCell o m X (R.getD j default) (at0 b j) (ofGrid (at0 E j)) l u
      else boxCell l u
  | .add a b =>
    let m := (nodeB bs a).1.size
    entries fun j l u =>
      if j < m then sumCell #[k.at a j, k.at b j] (ofGrid (at0 E j)) l else boxCell l u
  | .relu s => leaky 0 s
  | .leaky s a => leaky a s
  | _ => entries plane

/-! ### Twins

Two networks that are nearly the same, side by side in one graph: a compressed network and the
original, or one before and after a change. Bounds of each alone lose what they have in common. So
the difference of a node from its twin gets entries of its own, bounded from the difference of the
nodes before it, and the node is its twin plus the difference. In a form such as `y' − y` the twin
then cancels, and the difference is left. -/

/-- The nodes that have a twin. Any choice gives true bounds. -/
structure Twins where
  /-- For each node, its twin, a node before it. -/
  of : Array (Option Nat) := #[]
  /-- For each affine map whose output has an affine twin: its rows less those of the twin. -/
  rows : Array (Array FRow) := #[]
  deriving Inhabited

/-- A sparse row less another one: entry by entry when they read the same entries. -/
def lessRow (a b : Array (Nat × Rat)) : Array (Nat × Rat) :=
  if a.size = b.size ∧ (Array.zipWith (fun p q => p.1 == q.1) a b).all id then
    Array.zipWith (fun p q => (p.1, p.2 - q.2)) a b
  else a ++ b.map fun q => (q.1, -q.2)

/-- The twins given by pairs `(s, t)`: node `t` has the twin `s`. -/
def twinsOf (ops : Array GOp) (ps : List (Nat × Nat)) : Twins :=
  let tw := ps.foldl (fun a p => a.setIfInBounds p.2 (some p.1))
    (Array.replicate (ops.size + 1) none)
  { of := tw,
    rows := (Array.range ops.size).map fun i =>
      match ops.getD i default, tw.getD (i + 1) none with
      | .affine _ rows _, some (s + 1) => match ops.getD s default with
        | .affine _ rows' _ => (Array.range rows.size).map fun j =>
            frow (lessRow (rows.getD j #[]) (rows'.getD j #[]))
        | _ => #[]
      | _, _ => #[] }

/-- The twin of node `i`, if it is before it and has as many entries. -/
def Twins.at (T : Twins) (bs : Boxes) (i : Nat) : Option Nat :=
  match T.of.getD i none with
  | none => none
  | some s => if s < i ∧ (nodeB bs s).1.size = (nodeB bs i).1.size then some s else none

/-- The terms of the difference of two affine maps, and what their rounding may cost: those of `d`
from number `s`, for entries of size at most `X`, and those of `r` (`lessCell`). -/
def lessTerms (r : Option (FRow × Nat × Nat × Nat)) (d : FRow) (s X : Nat) :
    Array (Nat × Int) × Nat :=
  let a := d.row.terms.map fun p => (s + p.1, p.2)
  match r with
  | none => (a, d.weights.dev * X)
  | some (r, o, _, X') => (a ++ r.row.terms.map fun p => (o + p.1, p.2),
      d.weights.dev * X + r.weights.dev * X')

/-- The cell of the difference of entry `j` of two affine maps: the first map of the difference of
their inputs (`r`, from number `o`; nothing when they read the same node), plus the difference of
the maps of the input of the second (`d`, from number `s`). `m` and `m'` are the numbers of entries,
`X` and `X'` bounds of their sizes; `[l, u]` is known of the difference. -/
def lessCell (r : Option (FRow × Nat × Nat × Nat)) (d : FRow) (s m X : Nat) (b e l u : Rat) :
    Cell :=
  if d.places.top ≤ m ∧ r.all (fun q => decide (q.1.places.top ≤ q.2.2.1)) then
    let t := lessTerms r d s X
    { lo := .of t.1, same := true, c := dn fracBits (b - e) - (t.2 : Int),
      d := dn fracBits (-b - e) - (t.2 : Int), e := below l, abs := absRow t.1 }
  else boxCell l u

/-- What an entry of a ReLU `f` adds to that of its twin, when its input adds `d` in `[l, u]` (entry
`j` of the difference of node `c`): planes below 1 and −1 times it, less `e`. It is between `−f(−d)`
and `f(d)`. -/
def lessPlane (c : Nat) (l u e : Rat) (j : Nat) (A : Rat) : Plane :=
  if 0 ≤ A then
    let q := leakySlope 0 (-1) (-u) (-l)
    ([(c, j, -q)], leakyConst 0 (-1) q (-u) (-l) - e)
  else
    let q := leakySlope 0 (-1) l u
    ([(c, j, q)], leakyConst 0 (-1) q l u - e)

/-- The box of the difference of node `i + 1` from its twin `s`, from their boxes and from the
difference of their inputs. -/
def lessBox (T : Twins) (ops : Array GOp) (k : Known) (i s : Nat) : Array Rat × Array Rat :=
  let own := nodeB k.st.bs (i + 1)
  let twin := nodeB k.st.bs s
  let E := k.st.er.getD i #[]
  let E' := k.st.er.getD (s - 1) #[]
  let l := Array.zipWith (· - ·) own.1 twin.2
  let u := Array.zipWith (· - ·) own.2 twin.1
  match ops.getD i default, ops.getD (s - 1) default with
  | .relu c, .relu c' =>
    if 0 < s ∧ T.at k.st.bs c = some c' then
      let d := nodeB k.dbox c
      let e (j : Nat) : Rat := ofGrid (at0 E j) + ofGrid (at0 E' j)
      (l.mapIdx fun j x => max x (min 0 (at0 d.1 j) - e j),
        u.mapIdx fun j x => min x (max 0 (at0 d.2 j) + e j))
    else (l, u)
  | _, _ => (l, u)

/-- **The cells of the difference of node `i + 1` from its twin `s`**, known to be in `box`. -/
def lessCells (T : Twins) (ops : Array GOp) (frows : Array (Array FRow)) (k : Known) (i s : Nat)
    (box : Array Rat × Array Rat) : Array Cell :=
  let bs := k.st.bs
  let E := k.st.er.getD i #[]
  let E' := k.st.er.getD (s - 1) #[]
  let e (j : Nat) : Rat := ofGrid (at0 E j) + ofGrid (at0 E' j)
  let n := (nodeB bs (i + 1)).1.size
  let entries (f : Nat → Rat → Rat → Cell) : Array Cell :=
    (Array.range n).map fun j => f j (at0 box.1 j) (at0 box.2 j)
  let boxes := entries fun _ l u => boxCell l u
  if s = 0 then boxes
  else match ops.getD i default, ops.getD (s - 1) default with
  | .affine c rows b, .affine c' rows' b' =>
    if c ≠ c' ∧ T.at bs c ≠ some c' then boxes
    else
      let R := frows.getD i #[]
      let D := T.rows.getD i #[]
      let m := (nodeB bs c').1.size
      let o := k.off.getD c' 0
      let X := boxSize (nodeB bs c')
      let X' := boxSize (nodeB k.dbox c)
      let o' := k.doff.getD c 0
      entries fun j l u =>
        if j < rows.size ∧ j < b.size ∧ j < rows'.size ∧ j < b'.size ∧ j < D.size ∧ j < R.size then
          lessCell (if c = c' then none else some (R.getD j default, o', m, X')) (D.getD j default)
            o m X (at0 b j - at0 b' j) (e j) l u
        else boxCell l u
  | .add p q, .add p' q' =>
    if (p ≠ p' ∧ T.at bs p ≠ some p') ∨ (q ≠ q' ∧ T.at bs q ≠ some q') then boxes
    else
      let m := (nodeB bs p).1.size
      entries fun j l u =>
        if j < m then
          sumCell ((if p = p' then #[] else #[k.dat p j]) ++ (if q = q' then #[] else #[k.dat q j]))
            (e j) l
        else boxCell l u
  | .relu c, .relu c' =>
    if T.at bs c ≠ some c' then boxes
    else
      let x := nodeB bs c
      let y := nodeB bs c'
      let d := nodeB k.dbox c
      entries fun j l u =>
        if ¬ j < x.1.size then boxCell l u
        else if 0 ≤ at0 x.1 j ∧ 0 ≤ at0 y.1 j then sumCell #[k.dat c j] (e j) l
        else if at0 x.2 j ≤ 0 ∧ at0 y.2 j ≤ 0 then sumCell #[] (e j) l
        else
          let dl := at0 d.1 j
          let du := at0 d.2 j
          let p := intPlane fracBits k.dat k.lo (lessPlane c dl du (e j) j 1)
          let q := intPlane fracBits k.dat k.lo (lessPlane c dl du (e j) j (-1))
          { lo := .of p.1, ng := .of q.1, c := p.2, d := q.2, e := below l,
            abs := max (absRow p.1) (absRow q.1) }
  | _, _ => boxes

/-- What is known when only the input has cells. -/
def start (st : State) : Known :=
  let x := nodeB st.bs 0
  { st, off := #[0], doff := #[0], dbox := #[(#[], #[])], lo := x.1,
    cells := (Array.range x.1.size).map fun j => boxCell (at0 x.1 j) (at0 x.2 j) }

/-- The cells of the difference of node `i + 1` from its twin, if it has one. -/
def extendLess (T : Twins) (ops : Array GOp) (frows : Array (Array FRow)) (k : Known) (i : Nat) :
    Known :=
  let doff := k.doff.push k.cells.size
  match T.at k.st.bs (i + 1) with
  | none => { k with doff, dbox := k.dbox.push (#[], #[]) }
  | some s =>
    let box := lessBox T ops k i s
    { k with doff, dbox := k.dbox.push box, cells := k.cells ++ lessCells T ops frows k i s box,
             lo := k.lo ++ box.1 }

/-- The cells of node `i + 1`: its twin plus the difference, or those of its operation. -/
def nextCells (T : Twins) (ops : Array GOp) (frows : Array (Array FRow))
    (sl : Array (List (Nat × Rat))) (k : Known) (i : Nat) : Array Cell :=
  let own := nodeB k.st.bs (i + 1)
  match T.at k.st.bs (i + 1) with
  | none => cellsOf frows (sl.getD i []) k i (ops.getD i default)
  | some s => (Array.range own.1.size).map fun j =>
      sumCell #[k.at s j, k.dat (i + 1) j] 0 (at0 own.1 j)

/-- The cells of one more node, `i + 1`. -/
def extend (T : Twins) (ops : Array GOp) (frows : Array (Array FRow))
    (sl : Array (List (Nat × Rat))) (k : Known) (i : Nat) : Known :=
  { k with off := k.off.push k.cells.size, cells := k.cells ++ nextCells T ops frows sl k i,
           lo := k.lo ++ (nodeB k.st.bs (i + 1)).1 }

/-- The cells of every node, from a state. -/
def knownOf (T : Twins) (ops : Array GOp) (frows : Array (Array FRow)) (st : State) : Known :=
  (List.range ops.size).foldl
    (fun k i => extend T ops frows #[] (extendLess T ops frows k i) i) (start st)

/-! ### Narrower boxes -/

/-- The ranges from the bounds of an entry and of its opposite, rounded outward. -/
def pairUp : List Nat → List Int → List (Nat × Rat × Rat)
  | j :: js, a :: b :: vs => (j, Float.downQ (mkRat a (2 ^ formBits)),
      Float.upQ (mkRat (-b) (2 ^ formBits))) :: pairUp js vs
  | _, _ => []

/-- Ranges of the entries with the numbers `o + j`, together, in one sweep. -/
def sweepRanges (cells : Array Cell) (o : Nat) (js : List Nat) : Option (List (Nat × Rat × Rat)) :=
  (Sweep.run (fun n => .cell (cells.getD n default)) cells.size (js.flatMap fun j =>
    [(#[(o + j, 2 ^ formBits)], 0), (#[(o + j, -2 ^ formBits)], 0)])).map (pairUp js)

/-- `f` applied to each entry, on several cores when there are several. A task that waits for
another one keeps its memory while others start, so a single piece of work gets no task of its own.
-/
def onCores {α β : Type} (f : α → β) : List α → List β
  | [a] => [f a]
  | l => Par.map 1 f l

/-- Ranges of the entries `o + j`, many in each sweep, on several cores; those of `slow` where a
sweep gives none. -/
def rangesOf (cells : Array Cell) (o : Nat) (slow : List Nat → List (Nat × Rat × Rat))
    (js : List Nat) : List (Nat × Rat × Rat) :=
  (onCores (fun ch => (sweepRanges cells o ch).getD (slow ch))
    (Par.chunks (Sweep.together / 2) js)).flatten

/-- The first entry that entry `j` of node `i` reads, through sums (at most the given number of
them) back to an affine map; 0 if there is none. -/
def firstRead (ops : Array GOp) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | _, 0, _ => 0
  | n + 1, i + 1, j => match ops.getD i default with
    | .affine _ rows _ => ((rows.getD j #[])[0]?.map (·.1)).getD 0
    | .add a b => max (firstRead ops n a j) (firstRead ops n b j)
    | _ => 0

/-- How many sums `firstRead` goes through. A choice of the program. -/
def sumsRead : Nat := 4

/-- **Entries of node `i` that read the same entries, side by side**: the forms of a sweep then have
their terms in common. Those of a convolution are then grouped by their place in the image, not by
channel, and a sweep crosses only the part of the image that they see. -/
def grouped (ops : Array GOp) (i : Nat) (js : List Nat) : List Nat :=
  ((js.map fun j => (firstRead ops sumsRead i j, j)).mergeSort fun p q => decide (p.1 ≤ q.1)).map
    (·.2)

/-- The entries of node `i + 1` whose difference from the twin `s` matters: those that a ReLU reads,
unless both are on or both are off. -/
def wantedLess (ops : Array GOp) (bs : Boxes) (i s : Nat) : List Nat :=
  let x := nodeB bs (i + 1)
  let y := nodeB bs s
  if ops.any fun | .relu c => c == i + 1 | _ => false then
    (List.range x.1.size).filter fun j =>
      !(decide (0 ≤ at0 x.1 j) && decide (0 ≤ at0 y.1 j)) &&
        !(decide (at0 x.2 j ≤ 0) && decide (at0 y.2 j ≤ 0))
  else []

/-- The box of the difference of node `i + 1` from its twin, narrowed. -/
def narrowLess (T : Twins) (ops : Array GOp) (k : Known) (i : Nat) : Known :=
  match T.at k.st.bs (i + 1) with
  | none => k
  | some s =>
    let rs := rangesOf k.cells (k.doff.getD (i + 1) 0) (fun _ => [])
      (grouped ops (i + 1) (wantedLess ops k.st.bs i s))
    { k with dbox := rs.foldl (fun bs q => narrow bs (i + 1) q.1 q.2) k.dbox }

/-- Ranges of the entries of node `i + 1` that matter. A node with a twin gets the box of the twin
plus that of the difference: no sweep is needed for it. -/
def nodeRanges (ops : Array GOp) (tab : Array IRows) (T : Twins) (sl : Array (List (Nat × Rat)))
    (k : Known) (i : Nat) : List (Nat × Rat × Rat) :=
  match T.at k.st.bs (i + 1) with
  | none => rangesOf k.cells (k.off.getD (i + 1) 0)
      (·.map fun j => (j, entryRange ops tab k.st sl (i + 1) j))
      (grouped ops (i + 1) (wanted ops k.st.bs (i + 1)))
  | some s =>
    let x := nodeB k.st.bs s
    let d := nodeB k.dbox (i + 1)
    (wanted ops k.st.bs (i + 1)).map fun j => (j, at0 x.1 j + at0 d.1 j, at0 x.2 j + at0 d.2 j)

/-- Node `i + 1`: its box computed again, its cells, then its box narrowed. -/
def stepFast (ar : Arith) (ops : Array GOp) (tab : Array IRows) (frows : Array (Array FRow))
    (T : Twins) (sl : Array (List (Nat × Rat))) (k : Known) (i : Nat) : Known :=
  let k := extendLess T ops frows { k with st := again ar ops tab k.st i } i
  match ops.getD i default with
  | .affine _ _ _ | .add _ _ | .mul _ _ =>
    let k := extend T ops frows sl (narrowLess T ops k i) i
    let rs := nodeRanges ops tab T sl k i
    { k with st := { k.st with
        bs := rs.foldl (fun bs q => narrow bs (i + 1) q.1 q.2) k.st.bs } }
  | _ => extend T ops frows sl k i

/-- Whether the slopes given for ranges are factors only: any other depends on the coefficient of
one bound, so it does not serve many. -/
def onlyFactors (ops : Array GOp) (sl : Array (List (Nat × Rat))) : Bool :=
  (List.range sl.size).all fun i => (sl.getD i []).isEmpty || match ops.getD i default with
    | .relu _ | .leaky _ _ | .mul _ _ | .square _ => false
    | _ => true

/-- **`GraphProof.ranges` with many bounds in each sweep**, and the cells of the narrower boxes. -/
def rangesFast (ar : Arith) (ops : Array GOp) (tab : Array IRows) (frows : Array (Array FRow))
    (T : Twins) (sl : Array (List (Nat × Rat))) (st : State) : Known :=
  if onlyFactors ops sl then
    (List.range ops.size).foldl (stepFast ar ops tab frows T sl) (start st)
  else knownOf T ops frows (ranges ar ops tab sl st)

/-! ### Many leaves at once

The leaves under the same boxes, but for cuts of some entries, go back together, a lane for each
claim. An entry with a slope or a cut in some leaf has a form of its own in each lane. -/

/-- A claim to check at a leaf, with the entries cut on the way to it. -/
structure Todo where
  /-- What to check. -/
  o : Obl
  /-- The entries cut, as `(node, entry)`. A hint for speed: they are the ones worth a form of their
  own. -/
  cuts : List (Nat × Nat)

/-- The claims of the leaves of a tree, up to the next `ranges`, added to a list. -/
def todo (ar : Arith) (Q : Query) : Tree → State → List (Nat × Nat) → List Todo → List Todo
  | .leaf ls, st, cuts, acc => ((GraphProof.obls ar Q #[] st (.leaf ls)).map (⟨·, cuts⟩)) ++ acc
  | .split i j v t0 t1, st, cuts, acc =>
    let lu := nodeB st.bs i
    todo ar Q t0 (cutAt ar Q.ops i j (at0 lu.1 j, v) st) ((i, j) :: cuts)
      (todo ar Q t1 (cutAt ar Q.ops i j (v, at0 lu.2 j) st) ((i, j) :: cuts) acc)
  | .ranges _ _, _, _, acc => acc

/-- The form that must be at least 0 (`claimLow`, `anyLow`). -/
def goalPlane (Q : Query) (o : Obl) : Plane :=
  let top (c : List Rat) : List (Nat × Nat × Rat) := c.zipIdx.map fun p => (Q.ops.size, p.2, -p.1)
  match o.claim with
  | some i => let cd := Q.claims.getD i ([], 0); (top cd.1, cd.2)
  | none =>
    let qs := o.leaf.weights.zip Q.any
    let y := Farkas.combo (qs.map fun q => (q.1, q.2.c, q.2.d))
    let x := Farkas.combo (qs.map fun q => (q.1, q.2.a, 0))
    (top y.1 ++ x.1.zipIdx.map fun p => (0, p.2, -p.1), y.2)

/-- Whether a lower bound of the form of `goalPlane`, scaled, proves the claim. -/
def goalOk (o : Obl) (v : Int) : Bool :=
  match o.claim with
  | some _ => decide (0 ≤ v)
  | none => o.leaf.weights.all (fun w => decide (0 ≤ w)) && decide (0 < v)

/-- A lane: a state, with what its leaf gives for each operation. -/
structure Lane where
  /-- What is known at the leaf. -/
  st : State
  /-- The slopes and the factors, operation by operation. -/
  given : Array Given
  /-- The inputs of each softmax. -/
  soft : Array (Thunk (Array (Array SoftmaxLine.Entry)))
  deriving Inhabited

/-- The lane of a claim. -/
def laneOf (ops : Array GOp) (o : Obl) : Lane :=
  { st := o.st,
    given := (Array.range ops.size).map fun i =>
      givenOf (nodeB o.st.bs (i + 1)).1.size (o.leaf.slopes.getD i []),
    soft := ops.map fun op => Thunk.mk fun _ => softOf o.st.bs op }

/-- The entries that the planes of an output of an operation read. -/
def slots (bs : Boxes) (op : GOp) (j : Nat) : Array (Nat × Nat) :=
  match op with
  | .affine _ _ _ | .add _ _ => #[]
  | .relu s | .leaky s _ | .square s | .sigmoid s | .tanh s | .exp s | .recip s | .sin s | .cos s =>
    #[(s, j)]
  | .mul a b => #[(a, j), (b, j)]
  | .maxpool s groups => (groups.getD j #[]).map fun i => (s, i)
  | .softmax s => (Array.range (nodeB bs s).1.size).map fun i => (s, i)
  | .softrows s n => (Array.range n).map fun i => (s, j / n * n + i)

/-- Where an entry is among `slots`. Used only where it is right. -/
def slotAt (op : GOp) (j s i : Nat) : Nat :=
  match op with
  | .mul a _ => if s = a then 0 else 1
  | .maxpool _ groups => (groups.getD j #[]).idxOf i
  | .softmax _ => i
  | .softrows _ n => i - j / n * n
  | _ => 0

/-- A plane as coefficients of the entries `ss` and a constant, over `2^formBits`, or the constant
`box` if it reads others. -/
def spread (k : Known) (ss : Array (Nat × Nat)) (pos : Nat → Nat → Nat) (box : Rat) (p : Plane) :
    Array Int × Int :=
  if p.1.all fun t => decide (ss[pos t.1 t.2.1]? = some (t.1, t.2.1)) then
    (p.1.foldl (fun a t => a.modify (pos t.1 t.2.1) (· + dn formBits t.2.2))
      (Array.replicate ss.size 0),
      (p.1.map fun t => cost formBits t.2.2 (at0 k.lo (k.at t.1 t.2.1))).sum + dn formBits p.2)
  else (#[], dn formBits box)

/-- Entry `j` of node `i` back with a form of its own in each lane; the cell `q` if it is of no use
there. -/
def ownStep (ops : Array GOp) (k : Known) (ls : Array Lane) (i j : Nat) (q : Cell) : Step :=
  let box (r : Nat) (A : Rat) : Rat :=
    let b := nodeB (ls.getD r default).st.bs i
    lowAt b.1 b.2 j A
  let real (x : Int) : Rat := mkRat x (2 ^ formBits)
  match i with
  | 0 => .own #[] fun r x => (#[], dn formBits (box r (real x)))
  | i + 1 =>
    let op := ops.getD i default
    let ss := slots k.st.bs op j
    if ss.isEmpty ||
        !(ss.all fun t => decide (t.1 ≤ i) && decide (t.2 < (nodeB k.st.bs t.1).1.size)) then
      .cell q
    else .own (ss.map fun t => k.at t.1 t.2) fun r x =>
      let L := ls.getD r default
      let A := real x
      if x = 0 then (#[], 0)
      else spread k ss (slotAt op j) (box r A)
        (planeOf L.st i op (L.given.getD i #[]) (L.soft.getD i (Thunk.pure #[])).get j A)

/-- The outputs of an operation that depend on entry `j` of node `s` other than by a sum. -/
def touched (bs : Boxes) (op : GOp) (s j : Nat) : List Nat :=
  match op with
  | .affine _ _ _ | .add _ _ => []
  | .relu t | .leaky t _ | .square t | .sigmoid t | .tanh t | .exp t | .recip t | .sin t | .cos t =>
    if s = t then [j] else []
  | .mul a b => if s = a ∨ s = b then [j] else []
  | .maxpool t groups =>
    if s = t then (List.range groups.size).filter fun g => (groups.getD g #[]).contains j else []
  | .softmax t => if s = t then List.range (nodeB bs s).1.size else []
  | .softrows t n => if s = t then (List.range n).map (j / n * n + ·) else []

/-- For each entry that a leaf gives a slope to, or that a cut changes, its node and its place. An
entry with a twin keeps its cell. -/
def marks (T : Twins) (ops : Array GOp) (k : Known) (ts : List Todo) :
    Array (Option (Nat × Nat)) :=
  let put (a : Array (Option (Nat × Nat))) (i j : Nat) : Array (Option (Nat × Nat)) :=
    if j < (nodeB k.st.bs i).1.size ∧ (T.at k.st.bs i).isNone then
      a.setIfInBounds (k.at i j) (some (i, j))
    else a
  let a := ts.foldl (fun a t => (List.range t.o.leaf.slopes.size).foldl (fun a i =>
    let two := match ops.getD i default with
      | .mul _ _ => 2
      | _ => 1
    (t.o.leaf.slopes.getD i []).foldl (fun a p => put a (i + 1) (p.1 / two)) a) a)
    (Array.replicate k.cells.size none)
  let cuts := ts.foldl (fun cs t => t.cuts.foldl (fun cs c =>
    if (cs.getD (k.at c.1 c.2) none).isSome then cs else cs.setIfInBounds (k.at c.1 c.2) (some c))
    cs) (Array.replicate k.cells.size (none : Option (Nat × Nat)))
  cuts.foldl (fun a c => match c with
    | none => a
    | some (s, j) => (List.range ops.size).foldl (fun a i =>
      (touched k.st.bs (ops.getD i default) s j).foldl (fun a j => put a (i + 1) j) a)
      (put a s j)) a

/-- What takes entry `n` back: its cell, or a form of its own in each lane where it has a mark. -/
def stepAt (ops : Array GOp) (k : Known) (ls : Array Lane) (ms : Array (Option (Nat × Nat)))
    (n : Nat) : Step :=
  let q := k.cells.getD n default
  match ms.getD n none with
  | none => .cell q
  | some (i, j) =>
    if k.at i j = n ∧ i ≤ ops.size ∧ j < (nodeB k.st.bs i).1.size then ownStep ops k ls i j q
    else .cell q

/-- Claims at leaves, together in one sweep; those that it does not prove, one by one. -/
def together (Q : Query) (tab : Array IRows) (T : Twins) (k : Known) (ts : List Todo) : Bool :=
  let slow (_ : Unit) : Bool := ts.all fun t => oblOk Q tab t.o
  let ps := ts.map fun t => goalPlane Q t.o
  if ps.all (readsOk k.st.bs Q.ops.size) then
    let ls := ((ts.map (·.o)).map (laneOf Q.ops)).toArray
    let ms := marks T Q.ops k ts
    match Sweep.run (stepAt Q.ops k ls ms) k.cells.size (ps.map (intPlane formBits k.at k.lo)) with
    | none => slow ()
    | some vs => (ts.zip vs).all fun p => goalOk p.1.o p.2 || oblOk Q tab p.1.o
  else slow ()

/-- Claims at leaves, many in each sweep, on several cores. -/
def todoOk (Q : Query) (tab : Array IRows) (T : Twins) (k : Known) (ts : List Todo) : Bool :=
  (onCores (together Q tab T k) (Par.chunks Sweep.together ts)).all id

/-! ### The check -/

/-- The parts of a tree from each `ranges` on. The quick bounds are a little weaker than those of
`GraphProof.obls`, by their rounding: with `retry`, a part that they do not prove is checked with
those, so that nothing is refused for the speed. -/
def partsOk (ar : Arith) (Q : Query) (tab : Array IRows) (frows : Array (Array FRow))
    (T : Twins) (retry : Bool) : Tree → State → Bool
  | .leaf _, _ => true
  | .split i j v t0 t1, st =>
    let lu := nodeB st.bs i
    partsOk ar Q tab frows T retry t0 (cutAt ar Q.ops i j (at0 lu.1 j, v) st) &&
      partsOk ar Q tab frows T retry t1 (cutAt ar Q.ops i j (v, at0 lu.2 j) st)
  | .ranges t sl, st =>
    let k := rangesFast ar Q.ops tab frows T sl st
    (todoOk Q tab T k (todo ar Q t k.st [] []) && partsOk ar Q tab frows T false t k.st) ||
    (retry && Par.all (oblOk Q tab) (GraphProof.obls ar Q tab st (.ranges t sl)))

/-- `partsOk` on several cores: one task for each part under the first splits. -/
def allParts (ar : Arith) (Q : Query) (tab : Array IRows) (frows : Array (Array FRow))
    (T : Twins) (retry : Bool) (t : Tree) (st : State) : Bool :=
  (onCores (fun p => partsOk ar Q tab frows T retry p.2 p.1) (parts ar Q st t)).all id

/-- Every leaf of a tree passes, from what is known at its root. -/
def treeOk (ar : Arith) (Q : Query) (tab : Array IRows) (frows : Array (Array FRow)) (T : Twins)
    (st : State) (t : Tree) : Bool :=
  (match todo ar Q t st [] [] with
    | [] => true
    | ts => todoOk Q tab T (knownOf T Q.ops frows st) ts) && allParts ar Q tab frows T true t st

/-- **The check** of a network computed as `ar` says: the graph is well formed, every operation
meets its conditions on the boxes, and every leaf passes. `ps`: pairs of nodes that are nearly the
same, if there are some (`twinsOf`). -/
def checkWith (ar : Arith) (Q : Query) (t : Tree) (ps : List (Nat × Nat) := []) : Bool :=
  let tab := tabOf Q.ops
  match forward ar Q.ops tab Q.lo Q.hi Q.ops.size with
  | none => false
  | some st => wellFormed Q.ops && Q.ops.all (·.fits st.bs) &&
      treeOk ar Q tab (frowsOf Q.ops) (twinsOf Q.ops ps) st t

/-- **The check** for the network over the real numbers. -/
def check (Q : Query) (t : Tree) (ps : List (Nat × Nat) := []) : Bool := checkWith exactA Q t ps

/-! ### Several queries on the same box

The disjuncts of a property ask several questions of one network and one box, often with nearly the
same splits. The ranges of a part of the box are then found once for all of them. -/

/-- A query and its proof tree. -/
abbrev Job := Query × Tree

/-- The jobs that start with a given split, with their two subtrees, and the others. -/
def sameSplit (i j : Nat) (v : Rat) : List Job → List (Query × Tree × Tree) × List Job
  | [] => ([], [])
  | (Q, t) :: qs =>
    let r := sameSplit i j v qs
    match t with
    | .split i' j' v' t0 t1 =>
      if i' = i ∧ j' = j ∧ v' = v then ((Q, t0, t1) :: r.1, r.2) else (r.1, (Q, t) :: r.2)
    | _ => (r.1, (Q, t) :: r.2)

/-- Whether a tree starts with ranges with no slopes given. -/
def startsPlain : Tree → Bool
  | .ranges _ sl => sl.isEmpty
  | _ => false

/-- What is left to check under the first splits of the jobs `qs`, which start from the same state:
states, each with the jobs that go on from there. The number bounds the steps; when it is used up,
the jobs go on one by one. -/
def jobsOf (ar : Arith) (ops : Array GOp) :
    Nat → State → List Job → List (State × List Job) → List (State × List Job)
  | 0, st, qs, acc => (qs.map fun q => (st, [q])) ++ acc
  | _ + 1, _, [], acc => acc
  | n + 1, st, (Q, t) :: qs, acc =>
    match t with
    | .leaf _ => jobsOf ar ops n st qs acc
    | .ranges t sl =>
      let r := qs.partition fun q => sl.isEmpty && startsPlain q.2
      (st, (Q, .ranges t sl) :: r.1) :: jobsOf ar ops n st r.2 acc
    | .split i j v t0 t1 =>
      let r := sameSplit i j v qs
      let lu := nodeB st.bs i
      jobsOf ar ops n (cutAt ar ops i j (at0 lu.1 j, v) st)
        ((Q, t0) :: r.1.map fun q => (q.1, q.2.1))
        (jobsOf ar ops n (cutAt ar ops i j (v, at0 lu.2 j) st)
          ((Q, t1) :: r.1.map fun q => (q.1, q.2.2)) (jobsOf ar ops n st r.2 acc))

/-- The parts of the jobs `qs` from the state `st` on: those that start with ranges with no slopes
given share them. -/
def jobOk (ar : Arith) (ops : Array GOp) (tab : Array IRows) (frows : Array (Array FRow))
    (T : Twins) (st : State) (qs : List Job) : Bool :=
  let k := Thunk.mk fun _ => rangesFast ar ops tab frows T #[] st
  qs.all fun q => match q.2 with
    | .ranges t sl =>
      if sl.isEmpty then
        (todoOk q.1 tab T k.get (todo ar q.1 t k.get.st [] []) &&
          partsOk ar q.1 tab frows T false t k.get.st) ||
        Par.all (oblOk q.1 tab) (GraphProof.obls ar q.1 tab st (.ranges t sl))
      else partsOk ar q.1 tab frows T true (.ranges t sl) st
    | t => partsOk ar q.1 tab frows T true t st

/-- The number of nodes of a tree. -/
def treeSize : Tree → Nat
  | .leaf _ => 1
  | .split _ _ _ t0 t1 => treeSize t0 + treeSize t1 + 1
  | .ranges t _ => treeSize t + 1

/-- **The check of several queries** on the network `ops`, whose rows are `tab` and `frows`, and on
the box of the first one. -/
def jobsOk (ar : Arith) (ops : Array GOp) (tab : Array IRows) (frows : Array (Array FRow))
    (T : Twins) : List Job → Bool
  | [] => true
  | q :: qs =>
    match forward ar ops tab q.1.lo q.1.hi ops.size with
    | none => false
    | some st =>
      let k := Thunk.mk fun _ => knownOf T ops frows st
      ops.all (·.fits st.bs) &&
        (q :: qs).all (fun q => match todo ar q.1 q.2 st [] [] with
          | [] => true
          | ts => todoOk q.1 tab T k.get ts) &&
        (onCores (fun p => jobOk ar ops tab frows T p.1 p.2)
          (jobsOf ar ops (((q :: qs).map fun q => treeSize q.2 + 1).sum + 1) st (q :: qs)
            [])).all id

end GraphFast

end NeuralNet

end Englib
