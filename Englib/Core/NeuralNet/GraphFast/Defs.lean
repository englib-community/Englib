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

/-- A row of an affine map with its weights rounded down to multiples of `2^(−fracBits)`. -/
structure FRow where
  /-- The weights, as integers over `2^fracBits`. -/
  row : Array (Nat × Int)
  /-- Above every index. -/
  top : Nat
  /-- The sum of the sizes of the integers. -/
  abs : Nat
  /-- How many weights are not exact. -/
  dev : Nat
  deriving Inhabited

/-- A row rounded. -/
def frow (row : Array (Nat × Rat)) : FRow :=
  let r := row.map fun p => (p.1, dn fracBits p.2)
  { row := r, top := row.foldl (fun t p => max t (p.1 + 1)) 0, abs := absRow r,
    dev := row.foldl (fun t p => if exactQ fracBits p.2 then t else t + 1) 0 }

/-- The rounded rows of every operation (nothing for those that are not affine). -/
def frowsOf (ops : Array GOp) : Array (Array FRow) :=
  ops.map fun
    | .affine _ rows _ => rows.map frow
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

/-- What the checker knows of a run, with each entry of the first nodes between two linear forms. -/
structure Known where
  /-- The boxes, the errors and the lines. -/
  st : State
  /-- The number of the first entry of each node, and one more. -/
  off : Array Nat
  /-- The forms of the entries of these nodes, one node after the other. -/
  cells : Array Cell
  /-- Lower ends of the entries. -/
  lo : Array Rat

/-- At least `−2^fracBits z` for `z ≥ l`. -/
def below (l : Rat) : Nat := (up fracBits (max 0 (-l))).toNat

/-- The cell of an entry known by its box. -/
def boxCell (l u : Rat) : Cell := { c := dn fracBits l, d := dn fracBits (-u), e := below l }

/-- The cell of an entry equal to a sum of entries, with a weight 1, but for an error of `e`. -/
def sumCell (js : Array Nat) (e l : Rat) : Cell :=
  { lo := js.map fun j => (j, 2 ^ fracBits), same := true, c := dn fracBits (-e),
    d := dn fracBits (-e), e := below l, abs := js.size * 2 ^ fracBits }

/-- The number of entry `j` of node `s`. -/
def Known.at (k : Known) (s j : Nat) : Nat := k.off.getD s 0 + j

/-- A plane in integers over `2^b`, over the numbers of the entries. -/
def intPlane (b : Nat) (k : Known) (p : Plane) : Lin :=
  ((p.1.map fun t => (k.at t.1 t.2.1, dn b t.2.2)).toArray,
    (p.1.map fun t => cost b t.2.2 (at0 k.lo (k.at t.1 t.2.1))).sum + dn b p.2)

/-- Whether a plane reads entries that exist, of nodes up to `i`. -/
def readsOk (bs : Boxes) (i : Nat) (p : Plane) : Bool :=
  p.1.all fun t => decide (t.1 ≤ i) && decide (t.2.1 < (nodeB bs t.1).1.size)

/-- The cell of an entry of node `i + 1` in `[l, u]`, from planes below it and below its opposite.
-/
def planeCell (k : Known) (i : Nat) (l u : Rat) (p q : Plane) : Cell :=
  if readsOk k.st.bs i p && readsOk k.st.bs i q then
    let a := intPlane fracBits k p
    let b := intPlane fracBits k q
    { lo := a.1, ng := b.1, c := a.2, d := b.2, e := below l, abs := max (absRow a.1) (absRow b.1) }
  else boxCell l u

/-- The cell of an entry in `[l, u]` of an affine map, from its rounded row, its bias and a bound of
its error; the input has `m` entries from number `s`, none larger than `X`. -/
def affineCell (s m X : Nat) (r : FRow) (b e l u : Rat) : Cell :=
  if r.top ≤ m then
    { s, lo := r.row, same := true, c := dn fracBits (b - e) - (r.dev * X : Nat),
      d := dn fracBits (-b - e) - (r.dev * X : Nat), e := below l, abs := r.abs }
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

/-- What is known when only the input has cells. -/
def start (st : State) : Known :=
  let x := nodeB st.bs 0
  { st, off := #[0, x.1.size], lo := x.1,
    cells := (Array.range x.1.size).map fun j => boxCell (at0 x.1 j) (at0 x.2 j) }

/-- The cells of one more node, `i + 1`. -/
def extend (ops : Array GOp) (frows : Array (Array FRow)) (sl : Array (List (Nat × Rat)))
    (k : Known) (i : Nat) : Known :=
  let new := cellsOf frows (sl.getD i []) k i (ops.getD i default)
  let own := nodeB k.st.bs (i + 1)
  { st := k.st, off := k.off.push (k.off.getD (i + 1) 0 + own.1.size), cells := k.cells ++ new,
    lo := k.lo ++ own.1 }

/-- The cells of every node, from a state. -/
def knownOf (ops : Array GOp) (frows : Array (Array FRow)) (st : State) : Known :=
  (List.range ops.size).foldl (extend ops frows #[]) (start st)

/-! ### Narrower boxes -/

/-- The ranges from the bounds of an entry and of its opposite, rounded outward. -/
def pairUp : List Nat → List Int → List (Nat × Rat × Rat)
  | j :: js, a :: b :: vs => (j, Float.downQ (mkRat a (2 ^ formBits)),
      Float.upQ (mkRat (-b) (2 ^ formBits))) :: pairUp js vs
  | _, _ => []

/-- Ranges of the entries `o + j`, together, in one sweep. -/
def sweepRanges (cells : Array Cell) (o : Nat) (js : List Nat) : Option (List (Nat × Rat × Rat)) :=
  (Sweep.run (fun n => .cell (cells.getD n default)) cells.size (js.flatMap fun j =>
    [(#[(o + j, 2 ^ formBits)], 0), (#[(o + j, -2 ^ formBits)], 0)])).map (pairUp js)

/-- Ranges of the entries `js` of node `i`, many in each sweep, on several cores; one by one
(`entryRange`) where a sweep gives none. -/
def rangesOf (ops : Array GOp) (tab : Array IRows) (sl : Array (List (Nat × Rat))) (k : Known)
    (i : Nat) (js : List Nat) : List (Nat × Rat × Rat) :=
  (Par.map 1 (fun ch => (sweepRanges k.cells (k.off.getD i 0) ch).getD
    (ch.map fun j => (j, entryRange ops tab k.st sl i j)))
    (Par.chunks (Sweep.together / 2) js)).flatten

/-- Node `i + 1`: its box computed again, its cells, then its box narrowed. -/
def stepFast (ar : Arith) (ops : Array GOp) (tab : Array IRows) (frows : Array (Array FRow))
    (sl : Array (List (Nat × Rat))) (k : Known) (i : Nat) : Known :=
  let k := extend ops frows sl { k with st := again ar ops tab k.st i } i
  match ops.getD i default with
  | .affine _ _ _ | .add _ _ | .mul _ _ =>
    let rs := rangesOf ops tab sl k (i + 1) (wanted ops k.st.bs (i + 1))
    { k with st := { k.st with
        bs := rs.foldl (fun bs q => narrow bs (i + 1) q.1 q.2) k.st.bs } }
  | _ => k

/-- Whether the slopes given for ranges are factors only: any other depends on the coefficient of
one bound, so it does not serve many. -/
def onlyFactors (ops : Array GOp) (sl : Array (List (Nat × Rat))) : Bool :=
  (List.range sl.size).all fun i => (sl.getD i []).isEmpty || match ops.getD i default with
    | .relu _ | .leaky _ _ | .mul _ _ | .square _ => false
    | _ => true

/-- **`GraphProof.ranges` with many bounds in each sweep**, and the cells of the narrower boxes. -/
def rangesFast (ar : Arith) (ops : Array GOp) (tab : Array IRows) (frows : Array (Array FRow))
    (sl : Array (List (Nat × Rat))) (st : State) : Known :=
  if onlyFactors ops sl then
    (List.range ops.size).foldl (stepFast ar ops tab frows sl) (start st)
  else knownOf ops frows (ranges ar ops tab sl st)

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
    if ss.isEmpty || !(ss.all fun t => decide (t.1 ≤ i) && decide (t.2 < (nodeB k.st.bs t.1).1.size))
    then .cell q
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

/-- For each entry that a leaf gives a slope to, or that a cut changes, its node and its place. -/
def marks (ops : Array GOp) (k : Known) (ts : List Todo) : Array (Option (Nat × Nat)) :=
  let put (a : Array (Option (Nat × Nat))) (i j : Nat) : Array (Option (Nat × Nat)) :=
    if j < (nodeB k.st.bs i).1.size then a.setIfInBounds (k.at i j) (some (i, j)) else a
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
      (touched k.st.bs (ops.getD i default) s j).foldl (fun a j => put a (i + 1) j) a) (put a s j)) a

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
def together (Q : Query) (tab : Array IRows) (k : Known) (ts : List Todo) : Bool :=
  let slow (_ : Unit) : Bool := ts.all fun t => oblOk Q tab t.o
  let ps := ts.map fun t => goalPlane Q t.o
  if ps.all (readsOk k.st.bs Q.ops.size) then
    let ls := ((ts.map (·.o)).map (laneOf Q.ops)).toArray
    let ms := marks Q.ops k ts
    match Sweep.run (stepAt Q.ops k ls ms) k.cells.size (ps.map (intPlane formBits k)) with
    | none => slow ()
    | some vs => (ts.zip vs).all fun p => goalOk p.1.o p.2 || oblOk Q tab p.1.o
  else slow ()

/-- Claims at leaves, many in each sweep, on several cores. -/
def todoOk (Q : Query) (tab : Array IRows) (k : Known) (ts : List Todo) : Bool :=
  (Par.map 1 (together Q tab k) (Par.chunks Sweep.together ts)).all id

/-! ### The check -/

/-- The parts of a tree from each `ranges` on. The quick bounds are a little weaker than those of
`GraphProof.obls`, by their rounding: with `retry`, a part that they do not prove is checked with
those, so that nothing is refused for the speed. -/
def partsOk (ar : Arith) (Q : Query) (tab : Array IRows) (frows : Array (Array FRow))
    (retry : Bool) : Tree → State → Bool
  | .leaf _, _ => true
  | .split i j v t0 t1, st =>
    let lu := nodeB st.bs i
    partsOk ar Q tab frows retry t0 (cutAt ar Q.ops i j (at0 lu.1 j, v) st) &&
      partsOk ar Q tab frows retry t1 (cutAt ar Q.ops i j (v, at0 lu.2 j) st)
  | .ranges t sl, st =>
    let k := rangesFast ar Q.ops tab frows sl st
    (todoOk Q tab k (todo ar Q t k.st [] []) && partsOk ar Q tab frows false t k.st) ||
    (retry && Par.all (oblOk Q tab) (GraphProof.obls ar Q tab st (.ranges t sl)))

/-- `partsOk` on several cores: one task for each part under the first splits. -/
def allParts (ar : Arith) (Q : Query) (tab : Array IRows) (frows : Array (Array FRow))
    (retry : Bool) (t : Tree) (st : State) : Bool :=
  (Par.map 1 (fun p => partsOk ar Q tab frows retry p.2 p.1) (parts ar Q st t)).all id

/-- Every leaf of a tree passes, from what is known at its root. -/
def treeOk (ar : Arith) (Q : Query) (tab : Array IRows) (frows : Array (Array FRow)) (st : State)
    (t : Tree) : Bool :=
  (match todo ar Q t st [] [] with
    | [] => true
    | ts => todoOk Q tab (knownOf Q.ops frows st) ts) && allParts ar Q tab frows true t st

/-- **The check** of a network computed as `ar` says: the graph is well formed, every operation
meets its conditions on the boxes, and every leaf passes. -/
def checkWith (ar : Arith) (Q : Query) (t : Tree) : Bool :=
  let tab := tabOf Q.ops
  match forward ar Q.ops tab Q.lo Q.hi Q.ops.size with
  | none => false
  | some st => wellFormed Q.ops && Q.ops.all (·.fits st.bs) && treeOk ar Q tab (frowsOf Q.ops) st t

/-- **The check** for the network over the real numbers. -/
def check (Q : Query) (t : Tree) : Bool := checkWith exactA Q t

end GraphFast

end NeuralNet

end Englib
