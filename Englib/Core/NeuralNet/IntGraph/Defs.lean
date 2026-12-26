/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Graph.Defs
public import Englib.Core.NeuralNet.Requant.Defs
public import Englib.Core.Parallel.Defs

/-!
# Integer networks as graphs of operations, and proofs of their properties: definitions

The definitions of `Englib.Core.NeuralNet.IntGraph` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace IntGraph

open Requant (Law isInt32)

/-! ### The network -/

/-- An operation on vectors of integers. Each reads the vectors of earlier nodes, by their index
(node 0 is the input):
* `lin src z rows b bits`: `y_i = b_i + Σ_{(j, w) ∈ rows_i} w (x_j − z)`: a convolution, a dense
  layer, the sum of a pooling, or a shift by a zero point and a scaling. `bits` is the width of the
  accumulator (0: a formula, not an accumulator of the runtime);
* `add a b bits`: the sum of two vectors;
* `pool src groups`: `y_k = max_{j ∈ groups_k} x_j` (a max pooling; a reordering or a selection,
  with one index in each group);
* `requant src laws z`: `y_j = z + laws_j(x_j)`, a 32-bit result;
* `clamp src lo hi`: `max(lo, min(hi, x))` (a saturation, a fused ReLU or ReLU6). -/
inductive IOp where
  /-- An affine map with sparse rows of `(index, weight)`. -/
  | lin (src : Nat) (z : Int) (rows : Array (Array (Nat × Int))) (b : Array Int) (bits : Nat)
  /-- The sum of two vectors. -/
  | add (a b : Nat) (bits : Nat)
  /-- The maximum over each group of indices. -/
  | pool (src : Nat) (groups : Array (Array Nat))
  /-- A requantisation, with a law per entry. -/
  | requant (src : Nat) (laws : Array Law) (z : Int)
  /-- A clamp. -/
  | clamp (src : Nat) (lo hi : Int)
  deriving Inhabited

/-- The nodes that an operation reads. -/
def IOp.reads : IOp → List Nat
  | .lin s _ _ _ _ | .pool s _ | .requant s _ _ | .clamp s _ _ => [s]
  | .add a b _ => [a, b]

/-- The vector of node `i` (empty if there is none). -/
def val (vs : Array (Array Int)) (i : Nat) : Array Int := vs.getD i #[]

/-- `Σ w (x_j − z)` over a sparse row. -/
def rowSum (z : Int) (x : Array Int) (row : Array (Nat × Int)) : Int :=
  row.foldl (fun s p => s + p.2 * (at0 x p.1 - z)) 0

/-- The greatest entry of `x` among the indices of a group (0 for an empty group). -/
def gmaxI (x : Array Int) (g : Array Nat) : Int :=
  match g.toList with
  | [] => 0
  | j :: js => js.foldl (fun m k => max m (at0 x k)) (at0 x j)

/-- `x` clamped to `[lo, hi]`. -/
def clampI (lo hi x : Int) : Int := max lo (min hi x)

/-- **The output of an operation**, from the vectors of the nodes before it. -/
def IOp.eval (vs : Array (Array Int)) : IOp → Array Int
  | .lin s z rows b _ => Array.zipWith (fun row bi => bi + rowSum z (val vs s) row) rows b
  | .add a b _ => Array.zipWith (· + ·) (val vs a) (val vs b)
  | .pool s groups => groups.map (gmaxI (val vs s))
  | .requant s laws z => Array.zipWith (fun (L : Law) x => z + L.run x) laws (val vs s)
  | .clamp s lo hi => (val vs s).map (clampI lo hi)

/-- **The vectors of all the nodes** of the network for the input `x`. -/
def run (ops : Array IOp) (x : Array Int) : Array (Array Int) :=
  ops.toList.foldl (fun vs op => vs.push (op.eval vs)) #[x]

/-- **The output of the network** for the input `x`: the vector of the last node. -/
def out (ops : Array IOp) (x : Array Int) : Array Int := val (run ops x) ops.size

/-! ### Boxes -/

/-- The lower and the upper ends of a node's entries. -/
abbrev Box := Array Int × Array Int

/-- The boxes of the nodes. -/
abbrev Boxes := Array Box

/-- The box of node `i`, empty if there is none. -/
def boxOf (bs : Boxes) (i : Nat) : Box := bs.getD i (#[], #[])

/-- The greatest magnitude of a signed accumulator of `bits` bits that it is checked against. -/
def cap (bits : Nat) : Int := 2 ^ (bits - 1) - 1

/-- For a sparse row over the box `[l, u]`: its least and its greatest value, and a bound on the sum
of the magnitudes of its terms. -/
def rowBounds (z : Int) (l u : Array Int) (row : Array (Nat × Int)) : Int × Int × Int :=
  row.foldl (fun s p =>
    let a := p.2 * (at0 l p.1 - z)
    let b := p.2 * (at0 u p.1 - z)
    (s.1 + min a b, s.2.1 + max a b, s.2.2 + max (a.natAbs : Int) (b.natAbs : Int)))
    (0, 0, 0)

/-- The box of the output of an operation, from the boxes of the nodes before it; `none` where its
conditions fail: an accumulator or a 32-bit number that may overflow, a law without valid
parameters, an empty group, limits out of order, sizes that differ. -/
def IOp.step (bs : Boxes) : IOp → Option Box
  | .lin s z rows b bits =>
    let lu := boxOf bs s
    let r := Array.zipWith (fun row bi => (bi, rowBounds z lu.1 lu.2 row)) rows b
    if rows.size = b.size ∧ (bits = 0 ∨
        r.all fun q => decide ((q.1.natAbs : Int) + q.2.2.2 ≤ cap bits)) then
      some (r.map fun q => q.1 + q.2.1, r.map fun q => q.1 + q.2.2.1)
    else none
  | .add a b bits =>
    let p := boxOf bs a
    let q := boxOf bs b
    let l := Array.zipWith (· + ·) p.1 q.1
    let u := Array.zipWith (· + ·) p.2 q.2
    if p.1.size = q.1.size ∧ (bits = 0 ∨
        (l.all (fun t => decide (-cap bits ≤ t)) && u.all fun t => decide (t ≤ cap bits))) then
      some (l, u)
    else none
  | .pool s groups =>
    let lu := boxOf bs s
    if groups.all (·.size > 0) then some (groups.map (gmaxI lu.1), groups.map (gmaxI lu.2))
    else none
  | .requant s laws z =>
    let lu := boxOf bs s
    let l := Array.zipWith (fun (L : Law) x => z + L.run x) laws lu.1
    let u := Array.zipWith (fun (L : Law) x => z + L.run x) laws lu.2
    if laws.size = lu.1.size ∧ laws.all (·.valid) ∧
        (Array.zipWith (fun (L : Law) x => L.fits x) laws lu.1).all id ∧
        (Array.zipWith (fun (L : Law) x => L.fits x) laws lu.2).all id ∧
        l.all isInt32 ∧ u.all isInt32 then some (l, u)
    else none
  | .clamp s lo hi =>
    let lu := boxOf bs s
    if lo ≤ hi then some (lu.1.map (clampI lo hi), lu.2.map (clampI lo hi)) else none

/-! ### Linear forms carried back

The coefficients are integers, in units of `2^(−fracBits)`. -/

/-- The bits after the point of the coefficients: a rounding of a slope must stay small after the
large factors of an addition (`2^20` in LiteRT, and about `2^30` for an exact formula). -/
def fracBits : Nat := 64

/-- The unit of the coefficients, `2^fracBits`. -/
def unit : Int := 2 ^ fracBits

/-- A linear form in the values of the nodes: the coefficients of each node's entries. -/
abbrev Table := Array (Array Int)

/-- `x + y`, the shorter one extended by zeros. -/
def addArr (x y : Array Int) : Array Int :=
  if x.isEmpty then y
  else (Array.range (max x.size y.size)).map fun j => at0 x j + at0 y j

/-- `v` added to the coefficients of node `s`. -/
def addTo (T : Table) (s : Nat) (v : Array Int) : Table := T.modify s (addArr · v)

/-- `acc + d · row` for a sparse row. -/
def rowAdd (d : Int) (row : Array (Nat × Int)) (acc : Array Int) : Array Int :=
  row.foldl (fun acc p => acc.modify p.1 (· + d * p.2)) acc

/-- From output `i`: `Σ A_i b_i` added to a constant, and `Σ A_i · row_i` to coefficients. -/
def linRows (rows : Array (Array (Nat × Int))) (b : Array Int) :
    Nat → List Int → Int × Array Int → Int × Array Int
  | _, [], r => r
  | i, A :: As, r => linRows rows b (i + 1) As
      (if A = 0 ∨ ¬ i < min rows.size b.size then r
        else (r.1 + A * at0 b i, rowAdd A (rows.getD i #[]) r.2))

/-- An affine map back: a constant, and coefficients of its input of `n` entries. -/
def linBack (z : Int) (rows : Array (Array (Nat × Int))) (b A : Array Int) (n : Nat) :
    Int × Array Int :=
  let r := linRows rows b 0 A.toList (0, Array.replicate n 0)
  (if z = 0 then r.1 else r.1 - z * r.2.foldl (· + ·) 0, r.2)

/-- A function of each entry back: for coefficient `a` of entry `j`, `line j a` gives `(d, k)` with
`a f(x_j) ≥ d x_j + k`. -/
def elemBack (line : Nat → Int → Int × Int) (A : Array Int) (n : Nat) : Int × Array Int :=
  let r := (Array.range n).map fun j => let a := at0 A j; if a = 0 then (0, 0) else line j a
  (r.foldl (fun s p => s + p.2) 0, r.map (·.1))

/-- The least of `c t` for `t` in `[l, u]`. -/
def lowAt (c l u : Int) : Int := min (c * l) (c * u)

/-- For a requantisation `f(x) = z + L(x)` over `[l, u]` and a coefficient `a`: a slope `d`, the one
given or the law's real factor times `a`, and `k` with `a f(x) ≥ d x + k`. Where `f` is constant
over `[l, u]`, no slope is needed. -/
def requantLine (L : Law) (z l u a : Int) (hint : Option Int) : Int × Int :=
  let fl := L.run l
  if fl = L.run u then (0, a * (z + fl))
  else
    let pq := L.slope
    let q : Int := pq.2
    let d := hint.getD (a * pq.1 / q)
    let B := max (l.natAbs : Int) (u.natAbs : Int)
    (d, (lowAt (a * pq.1 - d * q) l u - (a.natAbs : Int) * L.err B) / q + a * z)

/-- A slope for a clamp over `[l, u]` and a coefficient `a`: a side of the convex hull of its graph,
below it for `a ≥ 0` and above it for `a < 0`; the longer of the two sides where there are two. -/
def clampSlope (lo hi l u a : Int) : Int :=
  let p := max l lo
  let q := min u hi
  if q ≤ p then 0
  else if 0 ≤ a then (if u - lo < lo - l then 0 else a * (q - p) / (u - p))
  else if hi - l < u - hi then 0 else a * (q - p) / (q - l)

/-- For a clamp `f` to `[lo, hi]` over `[l, u]` and a coefficient `a`: a slope `d`, the one given or
that of `clampSlope`, and the best `k` with `a f(x) ≥ d x + k`: the difference is linear between
`lo` and `hi` and on each side of them, so it is least at an end or at one of them. -/
def clampLine (lo hi l u a : Int) (hint : Option Int) : Int × Int :=
  if l = u then (0, a * clampI lo hi l)
  else if lo ≤ l ∧ u ≤ hi then (a, 0)
  else if u ≤ lo then (0, a * lo)
  else if hi ≤ l then (0, a * hi)
  else
    let d := hint.getD (clampSlope lo hi l u a)
    let v (t : Int) := a * clampI lo hi t - d * t
    (d, min (min (v l) (v u)) (min (v (max l (min u lo))) (v (max l (min u hi)))))

/-- The index of a group with the greatest lower end. -/
def argLow (l : Array Int) (g : Array Nat) : Nat :=
  g.foldl (fun m k => if at0 l m < at0 l k then k else m) (g.getD 0 0)

/-- Weights, in units of `2^(−fracBits)`, for a line above a maximum: the entries are taken in turn,
and each new one is joined to the maximum of those before, in `[L, U]`, by the chord of
`max(0, x − m)`. The list is in reverse order. Any weights give true bounds. -/
def maxWeights (l u : Array Int) : List Nat → Int → Int → List (Nat × Int) → List (Nat × Int)
  | [], _, _, ws => ws
  | j :: js, L, U, ws =>
    let lo := at0 l j
    let hi := at0 u j
    if U ≤ lo then maxWeights l u js lo hi ((j, unit) :: ws.map fun p => (p.1, 0))
    else if hi ≤ L then maxWeights l u js L U ((j, 0) :: ws)
    else
      let s := (hi - L) * unit / ((hi - L) + (U - lo))
      maxWeights l u js (max L lo) (max U hi)
        ((j, s) :: ws.map fun p => (p.1, (unit - s) * p.2 / unit))

/-- For slopes `d_j` of the entries of a group and a coefficient `a`: a `k` with
`Σ d_j x_j + k ≤ a max x` over the box. The maximum is one of the entries, so `k` is the least over
them. -/
def maxConst (l u : Array Int) (a : Int) (ds : List (Nat × Int)) : Int :=
  let low (p : Nat × Int) (c : Int) := lowAt c (at0 l p.1) (at0 u p.1)
  let T := (ds.map fun p => low p (-p.2)).sum
  let v (p : Nat × Int) := T - low p (-p.2) + low p (a - p.2)
  match ds with
  | [] => 0
  | p :: ps => ps.foldl (fun m q => min m (v q)) (v p)

/-- The slopes of the entries of a group for a coefficient `a`: 1 on the entry of greatest lower end
if `a ≥ 0` or if it dominates the others, otherwise the weights of `maxWeights`. -/
def poolSlopes (l u : Array Int) (a : Int) (g : Array Nat) : List (Nat × Int) :=
  let j := argLow l g
  if 0 ≤ a ∨ g.all fun i => i == j || decide (at0 u i ≤ at0 l j) then [(j, a)]
  else match g.toList with
    | [] => []
    | i :: is => ((maxWeights l u is (at0 l i) (at0 u i) [(i, unit)]).map
        fun p => (p.1, a * p.2 / unit)).reverse

/-- The entry of a group that stands for its maximum, for a coefficient `a`: the one given, if
`a ≥ 0`, or the one of greatest lower end. -/
def poolEntry (l : Array Int) (g : Array Nat) (a : Int) (hint : Option Int) : Nat :=
  match hint with
  | some v => if 0 ≤ a then (v / unit).toNat else argLow l g
  | none => argLow l g

/-- A max pooling back, from output `k`: an output with a coefficient at least 0 is at least any
entry of its group (`poolEntry`); the one that dominates the others is the maximum; otherwise the
output lies below a line, or below its greatest value if a number is given for it in `hs`. -/
def poolBack (l u : Array Int) (groups : Array (Array Nat)) (hs : Array (Option Int)) :
    Nat → List Int → Int × Array Int → Int × Array Int
  | _, [], r => r
  | k, a :: As, r =>
    let g := groups.getD k #[]
    if a = 0 ∨ ¬ k < groups.size then poolBack l u groups hs (k + 1) As r
    else
      let j := poolEntry l g a (hs.getD k none)
      if g.contains j &&
          (decide (0 ≤ a) || g.all fun i => i == j || decide (at0 u i ≤ at0 l j)) then
        poolBack l u groups hs (k + 1) As (r.1, r.2.modify j (· + a))
      else
        let ds := poolSlopes l u a g
        if ds.map (·.1) = g.toList ∧ (hs.getD k none).isNone then
          poolBack l u groups hs (k + 1) As
            (r.1 + maxConst l u a ds, ds.foldl (fun acc p => acc.modify p.1 (· + p.2)) r.2)
        else poolBack l u groups hs (k + 1) As (r.1 + lowAt a (gmaxI l g) (gmaxI u g), r.2)

/-- Numbers given for some entries, as an array of `n` optional numbers (empty if none). -/
def hintArr (n : Nat) (hs : List (Nat × Int)) : Array (Option Int) :=
  if hs.isEmpty then #[]
  else hs.foldl (fun h p => h.setIfInBounds p.1 (some p.2)) (Array.replicate n none)

/-- **One operation back**: the coefficients `A` of its output become a constant and coefficients of
the nodes that it reads. -/
def opBack (bs : Boxes) (hs : List (Nat × Int)) (op : IOp) (A : Array Int) (c : Int) (T : Table) :
    Int × Table :=
  match op with
  | .lin s z rows b _ =>
    let r := linBack z rows b A (boxOf bs s).1.size
    (c + r.1, addTo T s r.2)
  | .add a b _ => (c, addTo (addTo T a A) b A)
  | .pool s groups =>
    let lu := boxOf bs s
    let r := poolBack lu.1 lu.2 groups (hintArr groups.size hs) 0 A.toList
      (0, Array.replicate lu.1.size 0)
    (c + r.1, addTo T s r.2)
  | .requant s laws z =>
    let lu := boxOf bs s
    let h := hintArr lu.1.size hs
    let r := elemBack (fun j a =>
      requantLine (laws.getD j default) z (at0 lu.1 j) (at0 lu.2 j) a (h.getD j none)) A lu.1.size
    (c + r.1, addTo T s r.2)
  | .clamp s lo hi =>
    let lu := boxOf bs s
    let h := hintArr lu.1.size hs
    let r := elemBack (fun j a =>
      clampLine lo hi (at0 lu.1 j) (at0 lu.2 j) a (h.getD j none)) A lu.1.size
    (c + r.1, addTo T s r.2)

/-- Parts `t_j` of the coefficients of a node, given for some entries, bounded by its box at once:
this is how a leaf uses a split on an entry of a node. -/
def takeBox (lu : Box) (ts : List (Nat × Int)) (c : Int) (A : Array Int) : Int × Array Int :=
  ts.foldl (fun r p => if p.1 < lu.1.size ∧ lu.1.size ≤ r.2.size then
    (r.1 + lowAt p.2 (at0 lu.1 p.1) (at0 lu.2 p.1), r.2.modify p.1 (· - p.2)) else r) (c, A)

/-- The least value of `Σ A_j x_j` over a box, from entry `j`. -/
def boxLow (lu : Box) : Nat → List Int → Int
  | _, [] => 0
  | j, a :: As => lowAt a (at0 lu.1 j) (at0 lu.2 j) + boxLow lu (j + 1) As

/-- What a leaf gives for a clause. -/
structure Leaf where
  /-- For each operation, slopes of some entries of its input, in units of `2^(−fracBits)`; for a
  pooling, numbers for some of its outputs (`poolBack`). -/
  slopes : Array (List (Nat × Int)) := #[]
  /-- For each node, parts of its coefficients to bound by its box (`takeBox`). -/
  parts : Array (List (Nat × Int)) := #[]
  /-- The weights of the inequalities of the clause (1 each if there are none). -/
  weights : List Int := []
  deriving Inhabited

/-- Back through the operations `n − 1, …, 0`, then over the box of the input: a lower bound of `c`
plus the form `T`. -/
def goBack (ops : Array IOp) (bs : Boxes) (L : Leaf) : Nat → Int → Table → Int
  | 0, c, T => c + boxLow (boxOf bs 0) 0 (T.getD 0 #[]).toList
  | i + 1, c, T =>
    let A := T.getD (i + 1) #[]
    if A.isEmpty then goBack ops bs L i c T
    else
      let r := takeBox (boxOf bs (i + 1)) (L.parts.getD (i + 1) []) c A
      let q := opBack bs (L.slopes.getD i []) (ops.getD i default) r.2 r.1
        (T.setIfInBounds (i + 1) #[])
      goBack ops bs L i q.1 q.2

/-- A lower bound of `c + A · (node i)`, in units of `2^(−fracBits)`. -/
def nodeLow (ops : Array IOp) (bs : Boxes) (L : Leaf) (i : Nat) (c : Int) (A : Array Int) : Int :=
  goBack ops bs L i c (addTo (Array.replicate (i + 1) #[]) i A)

/-! ### Narrower boxes -/

/-- The interval of entry `j` of node `i` cut by `[p.1, p.2]`. -/
def narrow (bs : Boxes) (i j : Nat) (p : Int × Int) : Boxes :=
  bs.modify i fun lu => (lu.1.modify j (max p.1), lu.2.modify j (min p.2))

/-- The box of node `i + 1` cut by the one that operation `i` gives from the boxes before it. -/
def again (ops : Array IOp) (bs : Boxes) (i : Nat) : Boxes :=
  match (ops.getD i default).step bs with
  | some r => bs.modify (i + 1) fun lu =>
      (Array.zipWith max lu.1 r.1, Array.zipWith min lu.2 r.2)
  | none => bs

/-- The boxes of the nodes after node `i` computed again, from narrower ones before them. -/
def refresh (ops : Array IOp) (bs : Boxes) (i : Nat) : Boxes :=
  (List.range (ops.size - i)).foldl (fun bs k => again ops bs (i + k)) bs

/-- The coefficients of one entry `j`: `s`. -/
def unitArr (j : Nat) (s : Int) : Array Int := (Array.replicate (j + 1) 0).setIfInBounds j s

/-- Integer bounds of entry `j` of node `i` by going back. -/
def entryRange (ops : Array IOp) (bs : Boxes) (i j : Nat) : Int × Int :=
  (-((-nodeLow ops bs {} i 0 (unitArr j unit)) / unit),
    (-nodeLow ops bs {} i 0 (unitArr j (-unit))) / unit)

/-- How many entries each task of `narrowNode` handles: each takes a pass back through the network.
Any value gives the same result. -/
def rangeChunk : Nat := 8

/-- The box of node `i` with the intervals of its entries `js` narrowed by going back. -/
def narrowNode (ops : Array IOp) (bs : Boxes) (i : Nat) (js : List Nat) : Boxes :=
  (Par.map rangeChunk (fun j => (j, entryRange ops bs i j)) js).foldl
    (fun bs q => narrow bs i q.1 q.2) bs

/-- Whether node `i` is an affine map of the input, or its requantisation: its box is then the best
one. -/
def ofInput (ops : Array IOp) (i : Nat) : Bool :=
  match ops.getD (i - 1) default with
  | .lin s _ _ _ _ => s == 0
  | .requant s _ _ => match ops.getD (s - 1) default with
    | .lin t _ _ _ _ => t == 0
    | _ => false
  | _ => false

/-- The entries of node `i` whose range matters: those that a clamp reads on both sides of one of
its limits. -/
def wanted (ops : Array IOp) (bs : Boxes) (i : Nat) : List Nat :=
  if i = 0 ∨ ofInput ops i then []
  else
    let lu := boxOf bs i
    (List.range lu.1.size).filter fun j => ops.any fun
      | .clamp s lo hi =>
        let l := at0 lu.1 j
        let u := at0 lu.2 j
        s == i && ((decide (l < lo) && decide (lo < u)) || (decide (l < hi) && decide (hi < u)))
      | _ => false

/-- **The boxes narrowed node by node**: by the operation again, from the narrower boxes before it,
then by going back. -/
def ranges (ops : Array IOp) (bs : Boxes) : Boxes :=
  (List.range ops.size).foldl (fun bs i =>
    let bs := again ops bs i
    narrowNode ops bs (i + 1) (wanted ops bs (i + 1))) bs

/-! ### The proof -/

/-- A linear inequality on the output, `c · y ≤ d`. -/
abbrev Ineq := List Int × Int

/-- A query: the network, the box of the integer inputs, and the claim on the outputs: every clause
holds, a clause being a list of inequalities of which at least one holds. -/
structure Query where
  /-- The operations. -/
  ops : Array IOp
  /-- Lower ends of the input box. -/
  lo : Array Int
  /-- Upper ends of the input box. -/
  hi : Array Int
  /-- The clauses. -/
  clauses : List (List Ineq)

/-- A proof tree. -/
inductive Tree where
  /-- A leaf: a backward bound for each clause, in order. -/
  | leaf (ls : List Leaf)
  /-- A case split on entry `j` of node `i`: at most `v`, then at least `v + 1`. -/
  | split (i j : Nat) (v : Int) (below above : Tree)
  /-- The boxes narrowed by `ranges`, for the subtree. -/
  | ranges (next : Tree)
  deriving Inhabited

/-- `x + w y`, the shorter list extended by zeros. -/
def axpy (w : Int) : List Int → List Int → List Int
  | [], x => x
  | y :: ys, [] => w * y :: axpy w ys []
  | y :: ys, x :: xs => (x + w * y) :: axpy w ys xs

/-- `Σ w (c, d)` over inequalities with weights. -/
def combo : List (Int × Ineq) → Ineq
  | [] => ([], 0)
  | (w, c, d) :: qs => let r := combo qs; (axpy w c r.1, w * d + r.2)

/-- Whether a box is empty: some lower end is above the upper one. -/
def isEmpty (lu : Box) : Bool := (Array.zipWith (fun l u : Int => decide (u < l)) lu.1 lu.2).any id

/-- The weights of a leaf, 1 each if it gives none. -/
def weightsOf (L : Leaf) (cl : List Ineq) : List Int :=
  if L.weights.isEmpty then cl.map fun _ => 1 else L.weights

/-- A lower bound of `Σ w (d − c · y)` over the inequalities of a clause, in units of
`2^(−fracBits)`. -/
def clauseLow (ops : Array IOp) (bs : Boxes) (L : Leaf) (cl : List Ineq) : Int :=
  let r := combo ((weightsOf L cl).zip cl)
  nodeLow ops bs L ops.size (r.2 * unit) (r.1.map fun c => -(c * unit)).toArray

/-- Whether a clause is proved. If every inequality fails, `c · y ≥ d + 1` in integers for each, so
that the weighted sum of `d − c · y` is at most minus the sum of the weights: a greater lower bound
is a contradiction. -/
def clauseOk (ops : Array IOp) (bs : Boxes) (L : Leaf) (cl : List Ineq) : Bool :=
  let ws := weightsOf L cl
  ws.all (fun w => decide (0 ≤ w)) &&
    decide (-((ws.zip cl).map (·.1)).sum * unit < clauseLow ops bs L cl)

/-- Whether the leaves prove every clause, on given boxes. -/
def leavesOk (ops : Array IOp) (bs : Boxes) : List (List Ineq) → List Leaf → Bool
  | [], _ => true
  | cl :: cls, ls => clauseOk ops bs (ls.headD {}) cl && leavesOk ops bs cls ls.tail

/-- The boxes of a case: entry `j` of node `i` cut, and the nodes after it computed again. -/
def cutAt (ops : Array IOp) (bs : Boxes) (i j : Nat) (p : Int × Int) : Boxes :=
  refresh ops (narrow bs i j p) i

/-- The parts of a tree under its first splits, with the boxes there: they are independent, and
checked on several cores. -/
def parts (ops : Array IOp) : Boxes → Tree → List (Boxes × Tree)
  | bs, .split i j v t0 t1 =>
    let lu := boxOf bs i
    parts ops (cutAt ops bs i j (at0 lu.1 j, v)) t0 ++
      parts ops (cutAt ops bs i j (v + 1, at0 lu.2 j)) t1
  | bs, .ranges t => parts ops (ranges ops bs) t
  | bs, t => [(bs, t)]

/-- Whether a tree proves the clauses, on given boxes. A case with an empty box needs no proof. -/
def treeOk (ops : Array IOp) (cls : List (List Ineq)) : Boxes → Tree → Bool
  | bs, .leaf ls => bs.any isEmpty || leavesOk ops bs cls ls
  | bs, .split i j v t0 t1 =>
    let lu := boxOf bs i
    treeOk ops cls (cutAt ops bs i j (at0 lu.1 j, v)) t0 &&
      treeOk ops cls (cutAt ops bs i j (v + 1, at0 lu.2 j)) t1
  | bs, .ranges t => treeOk ops cls (ranges ops bs) t

/-- Every operation reads nodes before its own: operation `i` gives node `i + 1`. -/
def wellFormed (ops : Array IOp) : Bool :=
  (List.range ops.size).all fun i => (ops.getD i default).reads.all fun s => decide (s ≤ i)

/-- Whether the rows of the affine maps read entries that exist, from the boxes of the nodes. -/
def indexed (ops : Array IOp) (bs : Boxes) : Bool :=
  ops.all fun
    | .lin s _ rows _ _ =>
      let n := (boxOf bs s).1.size
      rows.all fun row => row.all fun p => decide (p.1 < n)
    | _ => true

/-- The boxes of all the nodes by going forward through the first `n` operations; `none` if one
fails its conditions. -/
def forward (ops : Array IOp) (l u : Array Int) : Nat → Option Boxes
  | 0 => if l.size = u.size then some #[(l, u)] else none
  | i + 1 =>
    match forward ops l u i with
    | none => none
    | some bs => match (ops.getD i default).step bs with
      | none => none
      | some r => some (bs.push r)

/-- **The check**: the graph is well formed and reads entries that exist, every operation meets its
conditions on the boxes, and the tree proves the clauses (its parts on several cores). -/
def check (Q : Query) (t : Tree) : Bool :=
  match forward Q.ops Q.lo Q.hi Q.ops.size with
  | none => false
  | some bs => wellFormed Q.ops && indexed Q.ops bs &&
    (Par.map 1 (fun p => treeOk Q.ops Q.clauses p.1 p.2) (parts Q.ops bs t)).all id

/-! ### Convolutions as sparse rows -/

/-- A window over an image of `C` channels of `H × W` entries, stored channel after channel, row
after row: entry `(c, i, j)` is number `c H W + i W + j`. -/
structure Window where
  /-- The channels of the input. -/
  C : Nat
  /-- The rows of the input. -/
  H : Nat
  /-- The columns of the input. -/
  W : Nat
  /-- The rows of the window. -/
  kh : Nat
  /-- The columns of the window. -/
  kw : Nat
  /-- The vertical stride. -/
  sh : Nat := 1
  /-- The horizontal stride. -/
  sw : Nat := 1
  /-- The padding above. -/
  pt : Nat := 0
  /-- The padding on the left. -/
  pl : Nat := 0
  /-- The padding below. -/
  pb : Nat := 0
  /-- The padding on the right. -/
  pr : Nat := 0
  deriving Repr, Inhabited

/-- The rows of the output image. -/
def Window.outH (w : Window) : Nat := (w.H + w.pt + w.pb - w.kh) / w.sh + 1

/-- The columns of the output image. -/
def Window.outW (w : Window) : Nat := (w.W + w.pl + w.pr - w.kw) / w.sw + 1

/-- Where entry `(a, b)` of the window at the output position `(r, s)` falls in the input image:
`none` in the padding. -/
def Window.pos (w : Window) (r s a b : Nat) : Option (Nat × Nat) :=
  let i := r * w.sh + a
  let j := s * w.sw + b
  if w.pt ≤ i ∧ i < w.pt + w.H ∧ w.pl ≤ j ∧ j < w.pl + w.W then some (i - w.pt, j - w.pl)
  else none

/-- The index of entry `(c, i, j)`. -/
def Window.idx (w : Window) (c i j : Nat) : Nat := (c * w.H + i) * w.W + j

/-- The entries of channel `c` that the window at `(r, s)` covers. -/
def Window.cover (w : Window) (c r s : Nat) : List Nat :=
  (List.range w.kh).flatMap fun a => (List.range w.kw).filterMap fun b =>
    (w.pos r s a b).map fun p => w.idx c p.1 p.2

/-- A sparse row of a convolution: output channel `o` at `(r, s)`, whose kernel `K o c a b` reads
the `m` input channels from `first`. Weights 0 and entries in the padding are left out. -/
def Window.convRow (w : Window) (K : Nat → Nat → Nat → Int) (first m r s : Nat) :
    List (Nat × Int) :=
  (List.range m).flatMap fun c => (List.range w.kh).flatMap fun a =>
    (List.range w.kw).filterMap fun b =>
      if K c a b = 0 then none
      else (w.pos r s a b).map fun p => (w.idx (first + c) p.1 p.2, K c a b)

end IntGraph

end NeuralNet

end Englib
