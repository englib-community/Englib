/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Farkas.Defs
public import Englib.Core.NeuralNet.Graph.Defs
public import Englib.Core.NeuralNet.ProductLine.Defs
public import Englib.Core.NeuralNet.SmoothLine.Defs
public import Englib.Core.NeuralNet.SoftmaxLine.Defs
public import Englib.Core.NeuralNet.Sweep.Defs
public import Englib.Core.Share.Defs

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
open SmoothLine (Lines sigLines tanhLines expLines recipLines sinLines cosLines)

/-- The boxes of the nodes: node 0 is the input. -/
abbrev Boxes := Array (Array Rat × Array Rat)

/-- A linear form in the values of the nodes: the coefficients of each node's entries. -/
abbrev Table := Array (Array Rat)

/-- Whether an operation is known by the box of its output, and by lines, rather than as an exact
value plus an error. -/
def isSmooth : GOp → Bool
  | .sigmoid _ | .tanh _ | .softmax _ | .softrows _ _ | .exp _ | .recip _ | .sin _ | .cos _ => true
  | _ => false

/-- Whether an operation is a softmax. -/
def isSoft : GOp → Bool
  | .softmax _ | .softrows _ _ => true
  | _ => false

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

/-! ### Weights shared by rows

The rows of a convolution have the same few lists of weights, moved along the image, and those of
all its channels read the same entries. What is computed from them is then computed and kept
once. -/

/-- Whether two rows have the same indices. -/
def sameIx (a b : Array (Nat × Rat)) : Bool := a.isEqv b fun p q => p.1 == q.1

/-- Whether two rows have the same weights. -/
def sameWs (a b : Array (Nat × Rat)) : Bool := a.isEqv b fun p q => p.2 == q.2

/-- A number for the indices of a row, to find rows with the same ones. -/
def ixKey (a : Array (Nat × Rat)) : UInt64 :=
  let at_ (i : Nat) : UInt64 := hash (a[i]?.map (·.1))
  mixHash (hash a.size) (mixHash (at_ 0) (at_ (a.size - 1)))

/-- A number for the weights of a row, to find rows with the same ones. -/
def wsKey (a : Array (Nat × Rat)) : UInt64 :=
  let at_ (i : Nat) : UInt64 := hash (a[i]?.map fun p => (p.2.num, p.2.den))
  mixHash (hash a.size) (mixHash (at_ 0) (mixHash (at_ (a.size / 2)) (at_ (a.size - 1))))

/-- An affine map with its weights as integers over a common denominator: sums of integers are
quicker than those of fractions. -/
structure IRows where
  /-- The common denominator. -/
  den : Nat := 1
  /-- The number of rows. -/
  size : Nat := 0
  /-- A row, as integers over the denominator (empty after the last one). -/
  row : Nat → Array (Nat × Int) := fun _ => #[]
  /-- At least the sum of the sizes of the integers of each row. -/
  abs : Nat := 0
  /-- Whether the rows are long to go through, so that several cores help. -/
  large : Bool := false
  deriving Inhabited

/-- An affine map with more weights than this has its integer rows computed each time that they are
read: kept, they are most of the memory of the checker, and few checks read them more than twice. A
choice of the program. -/
def keptWeights : Nat := 2 ^ 17

/-- A row as integers over `D`. -/
def overRow (D : Nat) (row : Array (Nat × Rat)) : Array (Nat × Int) :=
  row.map fun p => (p.1, Farkas.overDen D p.2)

/-- The least common multiple, at once when `d` divides `D`, as it mostly does here. -/
def lcmTo (D d : Nat) : Nat := if D % d = 0 then D else D.lcm d

/-- A common denominator of the weights. -/
def rowsDen (rows : Array (Array (Nat × Rat))) : Nat :=
  (Share.map sameWs wsKey (fun row => row.foldl (fun D p => lcmTo D p.2.den) 1) rows).foldl
    lcmTo 1

/-- At least the sum of the sizes of the weights of each row, as integers over `D`: each weight
counts as the integer above it. -/
def rowsAbs (D : Nat) (rows : Array (Array (Nat × Rat))) : Nat :=
  D * (Share.map sameWs wsKey (fun row => row.foldl (fun s p =>
    s + (p.2.num.natAbs / p.2.den + 1)) 0) rows).foldl max 0

/-- The rows of an affine map over a common denominator (nothing for the other operations). -/
def intRows : GOp → IRows
  | .affine _ rows _ =>
    let D := rowsDen rows
    let abs := rowsAbs D rows
    let large := decide (keptWeights < rows.foldl (fun s row => s + row.size) 0)
    if large then ⟨D, rows.size, fun j => overRow D (rows.getD j #[]), abs, large⟩
    else
      let R := rows.map (overRow D)
      ⟨D, rows.size, fun j => R.getD j #[], abs, large⟩
  | _ => {}

/-- The integer rows of every operation. -/
def tabOf (ops : Array GOp) : Array IRows := ops.map intRows

/-! ### Boxes on a grid

The boxes of the affine maps are computed with integers: the numbers are rounded outward to
multiples of `2^(−gridBits)`. -/

/-- The bits after the point of the grid of the boxes: far below the rounding of any format, for
numbers of ordinary size. -/
def gridBits : Nat := 80

/-- `⌊x 2^k⌋`, without a normal form on the way. -/
def dn (k : Nat) (x : Rat) : Int := (x.num * 2 ^ k) / (x.den : Int)

/-- `⌈x 2^k⌉`. -/
def up (k : Nat) (x : Rat) : Int := -dn k (-x)

/-- A number of the grid. -/
def ofGrid (n : Int) : Rat := (n : Rat) / 2 ^ gridBits

/-- For a sparse row of integers and a box `[L, U]` of integers, `M` bounding the entries: the least
and the greatest value of the row, and a bound on the sum of the sizes of its terms. -/
def rowSums (L U M : Array Int) (row : Array (Nat × Int)) : Int × Int × Int :=
  row.foldl (fun s p =>
    if 0 ≤ p.2 then (s.1 + p.2 * at0 L p.1, s.2.1 + p.2 * at0 U p.1, s.2.2 + p.2 * at0 M p.1)
    else (s.1 + p.2 * at0 U p.1, s.2.1 + p.2 * at0 L p.1, s.2.2 - p.2 * at0 M p.1)) (0, 0, 0)

/-- The sums of a row (`rowSums`) divided by the common denominator `D`, plus the bias. -/
def rowBounds (D : Nat) (bi : Rat) (s : Int × Int × Int) : Int × Int × Int :=
  (s.1 / (D : Int) + dn gridBits bi, -((-s.2.1) / (D : Int)) + up gridBits bi,
    -((-s.2.2) / (D : Int)) + up gridBits (Float.qabs bi))

/-- How many rows of a large map each task goes through. A choice of the program. -/
def rowChunk : Nat := 32

/-- `f j` for each row `j`, below `n`; on several cores for a large map. -/
def IRows.each {α : Type} (T : IRows) (n : Nat) (f : Nat → α) : Array α :=
  if T.large then (Par.map rowChunk f (List.range (min T.size n))).toArray
  else (Array.range (min T.size n)).map f

/-- For each row of an affine map over the box `[l, u]`, on the grid: a lower and an upper bound of
the output, and a bound of `|b| + Σ |w_j x_j|`. -/
def affineBounds (T : IRows) (b l u : Array Rat) : Array (Int × Int × Int) :=
  let L := l.map (dn gridBits)
  let U := u.map (up gridBits)
  let M := Array.zipWith (fun p q : Int => max (-p) q) L U
  T.each b.size fun j => rowBounds T.den (at0 b j) (rowSums L U M (T.row j))

/-- The least and the greatest value of a row over a box, as `rowSums` finds them, side by side in
one integer, `K` bits apart: entry `j` of `P` holds the lower end of input `j` and then the upper
one, entry `j` of `N` the same two the other way round. One product serves both. -/
def rowPair (P N : Array Int) (row : Array (Nat × Int)) : Int :=
  row.foldl (fun s p => s + p.2 * (if 0 ≤ p.2 then at0 P p.1 else at0 N p.1)) 0

/-- The two integers that `rowPair` holds. -/
def unpair (K : Nat) (s : Int) : Int × Int :=
  let h := 2 ^ (K - 1)
  let lo := (s + h) % 2 ^ K - h
  (lo, (s - lo) / 2 ^ K)

/-- **The box of an affine map** over the box `[l, u]`: the first two numbers of `affineBounds` for
each row, quicker. -/
def affineBox (T : IRows) (b l u : Array Rat) : Array Rat × Array Rat :=
  let L := l.map (dn gridBits)
  let U := u.map (up gridBits)
  let size (m : Nat) (x : Int) : Nat := max m x.natAbs
  let K := Nat.log2 (T.abs * U.foldl size (L.foldl size 0)) + 2
  let P := Array.zipWith (fun x y : Int => x + 2 ^ K * y) L U
  let N := Array.zipWith (fun x y : Int => y + 2 ^ K * x) L U
  let r := T.each b.size fun j =>
    let s := unpair K (rowPair P N (T.row j))
    rowBounds T.den (at0 b j) (s.1, s.2, 0)
  (r.map fun q => ofGrid q.1, r.map fun q => ofGrid q.2.1)

/-- Bounds on the errors of the operations, on the grid: entry `j` of the output of operation `i` is
within entry `j` of `er[i]` of its exact value (nothing given: it is exact). -/
abbrev Errs := Array (Array Int)

/-- **How the operations are computed**, exactly or with errors. -/
structure Arith where
  /-- From the integer rows of an operation (`intRows`) and the boxes of the nodes: the box of its
  output and bounds on its errors (for a smooth operation the box alone matters, except a softmax,
  whose errors may be given); `none` where its conditions fail. -/
  step : IRows → Boxes → GOp → Option ((Array Rat × Array Rat) × Array Int)
  /-- Lines around an entry of the output of a smooth operation, for an entry of its input in
  `[l, u]`; `none` if there are none. -/
  line : GOp → Rat → Rat → Option Lines
  /-- Whether every softmax gives its exact value, so that it may be replaced by planes
  (`SoftmaxLine.plane`); otherwise it may where `step` bounds its errors, and is known by its box
  where it does not. -/
  soft : Bool := false

/-- The exact operations, over the real numbers. -/
def exactA : Arith where
  step T bs op :=
    if op.ok bs then
      match op with
      | .affine s _ b => some (affineBox T b (nodeB bs s).1 (nodeB bs s).2, #[])
      | op => some (op.box bs, #[])
    else none
  line
    | .sigmoid _, l, u => some (sigLines l u)
    | .tanh _, l, u => some (tanhLines l u)
    | .exp _, l, u => some (expLines l u)
    | .recip _, l, u => recipLines l u
    | .sin _, l, u => some (sinLines l u)
    | .cos _, l, u => some (cosLines l u)
    | _, _, _ => none
  soft := true

/-- What the checker knows of a run at a point of the proof. -/
structure State where
  /-- The boxes of the nodes. -/
  bs : Boxes := #[]
  /-- The bounds on the errors of the operations. -/
  er : Errs := #[]
  /-- For each operation, lines around the entries of its output (those of `lineSrc`). -/
  ls : Array (Array (Option Lines)) := #[]
  /-- Whether each softmax gives its exact value (`Arith.soft`). -/
  soft : Bool := false
  deriving Inhabited

/-- The node whose entries a smooth function of one variable reads one by one. -/
def lineSrc : GOp → Option Nat
  | .sigmoid s | .tanh s | .exp s | .recip s | .sin s | .cos s => some s
  | _ => none

/-- The lines of an operation, from the boxes of the nodes. -/
def linesOf (ar : Arith) (bs : Boxes) (op : GOp) : Array (Option Lines) :=
  match lineSrc op with
  | none => #[]
  | some s =>
    let lu := nodeB bs s
    (Array.range lu.1.size).map fun j => ar.line op (at0 lu.1 j) (at0 lu.2 j)

/-- `acc + d · row` for a sparse row of integers. -/
def rowAdd (d : Int) (row : Array (Nat × Int)) (acc : Array Int) : Array Int :=
  row.foldl (fun acc p => acc.modify p.1 (· + d * p.2)) acc

/-- The part of `Σ A_i y_i` from output `i` that comes from the inputs of an affine map, the `A_i`
integers. -/
def affineRows (R : Nat → Array (Nat × Int)) : Nat → List Int → Array Int → Array Int
  | _, [], acc => acc
  | i, A :: As, acc => affineRows R (i + 1) As (if A = 0 then acc else rowAdd A (R i) acc)

/-- `Σ A_i b_i` from output `i`, over the outputs that exist (`n` rows). -/
def affineConst (b : Array Rat) (n : Nat) : Nat → List Rat → Rat
  | _, [] => 0
  | i, A :: As => (if i < n then A * at0 b i else 0) + affineConst b n (i + 1) As

/-- An affine map back: `Σ A_i y_i` as a constant added to `c`, and coefficients of an input of `m`
entries. -/
def affineBack (T : IRows) (b : Array Rat) (A : Array Rat) (c : Rat) (m : Nat) :
    Rat × Array Rat :=
  let n := min T.size b.size
  let As := A.toList.take n
  let q := As.foldl (fun D w => D.lcm w.den) 1
  let u : Rat := 1 / (q * T.den : Nat)
  (c + affineConst b n 0 As,
    (affineRows T.row 0 (As.map (Farkas.overDen q)) (Array.replicate m 0)).map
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

/-- The number given for key `k`, from the head of the list, or `d`, and the rest of the list. -/
def pickOr (d : Rat) (k : Nat) : List (Nat × Rat) → Rat × List (Nat × Rat)
  | [] => (d, [])
  | p :: ps => if p.1 = k then (p.2, ps) else (d, p :: ps)

/-- A product of two nodes in the boxes `[l, u]` and `[m, v]` back, from entry `j`: the constant,
then the coefficients of the first and of the second. The slopes of entry `j` for the two are those
given for the keys `2 j` and `2 j + 1`; if there are none, `A` times the middles of the
intervals. -/
def mulBack (l u m v : Array Rat) :
    Nat → List Rat → List (Nat × Rat) → Rat → Array Rat → Array Rat → Rat × Array Rat × Array Rat
  | _, [], _, c, acc, acc' => (c, acc, acc')
  | j, A :: As, ps, c, acc, acc' =>
    let dp := pickOr (A * ProductLine.middle (at0 m j) (at0 v j)) (2 * j) ps
    let ep := pickOr (A * ProductLine.middle (at0 l j) (at0 u j)) (2 * j + 1) dp.2
    if A = 0 then mulBack l u m v (j + 1) As ep.2 c acc acc'
    else
      let d := roundSlope dp.1
      let e := roundSlope ep.1
      mulBack l u m v (j + 1) As ep.2
        (c + ProductLine.mulConst A d e (at0 l j) (at0 u j) (at0 m j) (at0 v j))
        (bump acc j d) (bump acc' j e)

/-- A square back, from entry `j`, over an input in the box `[l, u]`: the slope of an entry is the
one given, or `2 A` times the middle of its interval. -/
def squareBack (l u : Array Rat) :
    Nat → List Rat → List (Nat × Rat) → Rat → Array Rat → Rat × Array Rat
  | _, [], _, c, acc => (c, acc)
  | j, A :: As, ps, c, acc =>
    let dp := pickOr (2 * A * ProductLine.middle (at0 l j) (at0 u j)) j ps
    if A = 0 then squareBack l u (j + 1) As dp.2 c acc
    else
      let d := roundSlope dp.1
      squareBack l u (j + 1) As dp.2
        (c + ProductLine.squareConst A d (at0 l j) (at0 u j)) (bump acc j d)

/-- A softmax of rows of `n` entries back, from entry `j` of its output, in the box `[l, u]`: a part
of the coefficient `A` uses a plane (`SoftmaxLine.plane`), the rest the box. The part is `A` times
the factor given for the entry, 0 if there is none. `rows` describes the inputs, and `E` bounds the
errors of the entries on the grid: the plane is for the exact value. -/
def softBack (rows : Array (Array SoftmaxLine.Entry)) (n : Nat) (E : Array Int) (l u : Array Rat) :
    Nat → List Rat → List (Nat × Rat) → Rat → Array Rat → Rat × Array Rat
  | _, [], _, c, acc => (c, acc)
  | j, A :: As, ps, c, acc =>
    let fp := pickOr 0 j ps
    let B := roundSlope (A * fp.1)
    if A = 0 then softBack rows n E l u (j + 1) As fp.2 c acc
    else if B = 0 ∨ ¬ j < l.size then softBack rows n E l u (j + 1) As fp.2 (c + lowAt l u j A) acc
    else
      let e := ofGrid (at0 E j)
      let r := SoftmaxLine.plane (rows.getD (j / n) #[]) (j / n * n) (j % n) B
        (at0 l j - e) (at0 u j + e)
      softBack rows n E l u (j + 1) As fp.2 (c + lowAt l u j (A - B) + r.1 - Float.qabs B * e)
        (r.2.foldl (fun acc p => bump acc p.1 p.2) acc)

/-- The inputs of a softmax of rows of `n` entries, in the box `[l, u]`. -/
def softRows (n : Nat) (l u : Array Rat) : Array (Array SoftmaxLine.Entry) :=
  (Array.range ((l.size + n - 1) / n)).map fun k =>
    (Array.range n).map fun j => SoftmaxLine.entry (at0 l (k * n + j)) (at0 u (k * n + j))

/-- The length of the rows of a softmax, for an input of `m` entries. -/
def softLen (m : Nat) : GOp → Nat
  | .softrows _ n => n
  | _ => m

/-- A smooth function of one variable back, from entry `j` of its output, in the box `[l, u]`: a
part of the coefficient `A` uses the lines, the rest the box. The part is `A` times a factor: 1, or
the one given for the entry. -/
def smoothBack (ls : Array (Option Lines)) (l u : Array Rat) :
    Nat → List Rat → List (Nat × Rat) → Rat → Array Rat → Rat × Array Rat
  | _, [], _, c, acc => (c, acc)
  | j, A :: As, ps, c, acc =>
    let fp := pickFactor j ps
    if A = 0 then smoothBack ls l u (j + 1) As fp.2 c acc
    else
      match ls.getD j none with
      | none => smoothBack ls l u (j + 1) As fp.2 (c + lowAt l u j A) acc
      | some r =>
        let B := roundSlope (A * fp.1)
        let c := c + lowAt l u j (A - B)
        if 0 ≤ B then smoothBack ls l u (j + 1) As fp.2 (c + B * r.b) (bump acc j (B * r.a))
        else smoothBack ls l u (j + 1) As fp.2 (c + B * r.d) (bump acc j (B * r.c))

/-- `x + y`, the shorter one extended by zeros. -/
def addArr (x y : Array Rat) : Array Rat :=
  if x.isEmpty then y
  else (Array.range (max x.size y.size)).map fun j => at0 x j + at0 y j

/-- `v` added to the coefficients of node `s`. -/
def addTo (T : Table) (s : Nat) (v : Array Rat) : Table := T.modify s (addArr · v)

/-- As many zeros as node `s` has entries. -/
def zerosOf (bs : Boxes) (s : Nat) : Array Rat := Array.replicate (nodeB bs s).1.size 0

/-- **One operation back**: the coefficients `A` of its output `i` become a constant and
coefficients of the nodes that it reads. A softmax uses the box of its output, and planes for the
entries that have a factor. -/
def opBack (tab : Array IRows) (st : State) (sl : Array (List (Nat × Rat))) (i : Nat)
    (op : GOp) (A : Array Rat) (c : Rat) (T : Table) : Rat × Table :=
  let bs := st.bs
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
  | .mul a b =>
    let p := nodeB bs a
    let q := nodeB bs b
    let r := mulBack p.1 p.2 q.1 q.2 0 A.toList (sl.getD i []) c (zerosOf bs a) (zerosOf bs b)
    (r.1, addTo (addTo T a r.2.1) b r.2.2)
  | .square s =>
    let lu := nodeB bs s
    let r := squareBack lu.1 lu.2 0 A.toList (sl.getD i []) c (zerosOf bs s)
    (r.1, addTo T s r.2)
  | .sigmoid s | .tanh s | .exp s | .recip s | .sin s | .cos s =>
    let lu := nodeB bs (i + 1)
    let r := smoothBack (st.ls.getD i #[]) lu.1 lu.2 0 A.toList (sl.getD i []) c (zerosOf bs s)
    (r.1, addTo T s r.2)
  | .softmax s | .softrows s _ =>
    let lu := nodeB bs (i + 1)
    let ps := sl.getD i []
    let xy := nodeB bs s
    let n := softLen xy.1.size op
    let E := st.er.getD i #[]
    if ps.isEmpty || (!st.soft && E.isEmpty) || n == 0 then (c + boxLow lu.1 lu.2 0 A.toList, T)
    else
      let r := softBack (softRows n xy.1 xy.2) n E lu.1 lu.2 0 A.toList ps c (zerosOf bs s)
      (r.1, addTo T s r.2)

/-- Every operation reads nodes before its own: operation `i` gives node `i + 1`. -/
def wellFormed (ops : Array GOp) : Bool :=
  (List.range ops.size).all fun i => (reads (ops.getD i default)).all fun s => decide (s ≤ i)

/-- `Σ |A_j| E_j` from entry `j`, over the grids of the two (`slopeBits`, `gridBits`), each `|A_j|`
rounded up. -/
def errSum (E : Array Int) : Nat → List Rat → Int
  | _, [] => 0
  | j, A :: As => (if A.num = 0 then 0 else up slopeBits (Float.qabs A) * at0 E j) +
      errSum E (j + 1) As

/-- What errors bounded by `E` may take from `Σ A_j y_j`. -/
def errCost (E : Array Int) (A : Array Rat) : Rat :=
  if E.isEmpty then 0 else (errSum E 0 A.toList : Rat) / 2 ^ (slopeBits + gridBits)

/-- Back through the operations `n − 1, …, 0`, then over the box of the input: a lower bound of `c`
plus the form `T`. Each operation costs what its errors may take. -/
def goBack (ops : Array GOp) (tab : Array IRows) (st : State) (sl : Array (List (Nat × Rat))) :
    Nat → Rat → Table → Rat
  | 0, c, T => c + boxLow (nodeB st.bs 0).1 (nodeB st.bs 0).2 0 (T.getD 0 #[]).toList
  | i + 1, c, T =>
    let A := T.getD (i + 1) #[]
    if A.isEmpty then goBack ops tab st sl i c T
    else
      let op := ops.getD i default
      let c := if isSmooth op then c else c - errCost (st.er.getD i #[]) A
      let r := opBack tab st sl i op A c (T.setIfInBounds (i + 1) #[])
      goBack ops tab st sl i r.1 r.2

/-- A lower bound of `c + C · (node i) + e · (input)`. -/
def nodeLow (ops : Array GOp) (tab : Array IRows) (st : State)
    (sl : Array (List (Nat × Rat))) (i : Nat) (c : Rat) (C e : Array Rat) : Rat :=
  goBack ops tab st sl i c (addTo (addTo (Array.replicate (i + 1) #[]) i C) 0 e)

/-! ### Narrower boxes -/

/-- The interval of entry `j` of node `i` cut by `[p.1, p.2]`. -/
def narrow (bs : Boxes) (i j : Nat) (p : Rat × Rat) : Boxes :=
  bs.modify i fun lu => (lu.1.modify j (max p.1), lu.2.modify j (min p.2))

/-- The coefficients of one entry `j`, times `s`. -/
def unitArr (j : Nat) (s : Rat) : Array Rat := (Array.replicate (j + 1) 0).setIfInBounds j s

/-- Bounds of entry `j` of node `i` by going back with the slopes `sl`, rounded outward. -/
def entryRange (ops : Array GOp) (tab : Array IRows) (st : State) (sl : Array (List (Nat × Rat)))
    (i j : Nat) : Rat × Rat :=
  (Float.downQ (nodeLow ops tab st sl i 0 (unitArr j 1) #[]),
    Float.upQ (-nodeLow ops tab st sl i 0 (unitArr j (-1)) #[]))

/-- The box of node `i` with the intervals of its entries `js` narrowed by going back. -/
def narrowNode (ops : Array GOp) (tab : Array IRows) (st : State)
    (sl : Array (List (Nat × Rat))) (i : Nat) (js : List Nat) : Boxes :=
  (Par.map Farkas.rangeChunk (fun j => (j, entryRange ops tab st sl i j)) js).foldl
    (fun bs q => narrow bs i q.1 q.2) st.bs

/-- Whether an operation is an affine map of the input. -/
def ofInput : GOp → Bool
  | .affine s _ _ => s == 0
  | _ => false

/-- The entries of node `i` whose range matters: those of unknown sign that a ReLU reads, and all
those that another function reads. None for an affine map of the input: its interval is exact. -/
def wanted (ops : Array GOp) (bs : Boxes) (i : Nat) : List Nat :=
  let lu := nodeB bs i
  let uses (p : GOp → Bool) := ops.any p
  if ofInput (ops.getD (i - 1) default) then []
  else if uses fun
      | .maxpool s _ | .sigmoid s | .tanh s | .softmax s | .softrows s _ | .square s | .exp s
      | .recip s | .sin s | .cos s => s == i
      | .mul a b => a == i || b == i
      | _ => false then
    List.range lu.1.size
  else if uses fun | .relu s | .leaky s _ => s == i | _ => false then
    (List.range lu.1.size).filter fun j => decide (at0 lu.1 j < 0) && decide (0 < at0 lu.2 j)
  else []

/-- The box of node `i + 1` cut by the one that operation `i` gives from the boxes before it, and
its errors and its lines computed again from these boxes. -/
def again (ar : Arith) (ops : Array GOp) (tab : Array IRows) (st : State) (i : Nat) : State :=
  let op := ops.getD i default
  match ar.step (tab.getD i default) st.bs op with
  | some r =>
    { bs := st.bs.modify (i + 1) fun lu =>
        (Array.zipWith max lu.1 r.1.1, Array.zipWith min lu.2 r.1.2),
      er := st.er.setIfInBounds i r.2,
      ls := st.ls.setIfInBounds i (linesOf ar st.bs op),
      soft := st.soft }
  | none => st

/-- What going forward through the first `n` operations gives; `none` if one fails its
conditions. -/
def forward (ar : Arith) (ops : Array GOp) (tab : Array IRows) (l u : Array Rat) :
    Nat → Option State
  | 0 => some { bs := #[(l, u)], soft := ar.soft }
  | i + 1 =>
    match forward ar ops tab l u i with
    | none => none
    | some st =>
      match ar.step (tab.getD i default) st.bs (ops.getD i default) with
      | none => none
      | some r => some ⟨st.bs.push r.1, st.er.push r.2,
          st.ls.push (linesOf ar st.bs (ops.getD i default)), st.soft⟩

/-- **The boxes narrowed node by node**: by the operation again, from the narrower boxes before it,
then by going back with the slopes `sl`. The errors and the lines, computed again, get smaller and
tighter too. -/
def ranges (ar : Arith) (ops : Array GOp) (tab : Array IRows) (sl : Array (List (Nat × Rat)))
    (st : State) : State :=
  (List.range ops.size).foldl (fun st i =>
    let st := again ar ops tab st i
    match ops.getD i default with
    | .affine _ _ _ | .add _ _ | .mul _ _ =>
      { st with bs := narrowNode ops tab st sl (i + 1) (wanted ops st.bs (i + 1)) }
    | _ => st) st

/-- The lines of the operations that read entry `j` of node `i`, computed again for that entry. -/
def relines (ar : Arith) (ops : Array GOp) (i j : Nat) (st : State) : State :=
  let lu := nodeB st.bs i
  { st with ls := st.ls.mapIdx fun k r =>
      let op := ops.getD k default
      if lineSrc op = some i ∧ j < lu.1.size then
        r.setIfInBounds j (ar.line op (at0 lu.1 j) (at0 lu.2 j))
      else r }

/-- A case: the interval of entry `j` of node `i` cut by `p`. -/
def cutAt (ar : Arith) (ops : Array GOp) (i j : Nat) (p : Rat × Rat) (st : State) : State :=
  relines ar ops i j { st with bs := narrow st.bs i j p }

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
  /-- The boxes narrowed by `ranges`, for the subtree. The same slopes serve for every bound, so
  the useful ones are factors: those of the planes of a softmax, which has none by default. -/
  | ranges (next : Tree) (slopes : Array (List (Nat × Rat)) := #[])

/-- Something to check. -/
structure Obl where
  /-- What is known there. -/
  st : State
  /-- The claim (`none`: at least one of `any`). -/
  claim : Option Nat
  /-- The leaf. -/
  leaf : Leaf

/-- A lower bound of `d − c · y`. -/
def claimLow (Q : Query) (tab : Array IRows) (st : State) (L : Leaf) (c : List Rat)
    (d : Rat) : Rat :=
  nodeLow Q.ops tab st L.slopes Q.ops.size d (c.map (- ·)).toArray #[]

/-- A lower bound of `Σ w (d − a · x − c · y)` over the claims of `any`. -/
def anyLow (Q : Query) (tab : Array IRows) (st : State) (L : Leaf) : Rat :=
  let qs := L.weights.zip Q.any
  let o := Farkas.combo (qs.map fun q => (q.1, q.2.c, q.2.d))
  let e := Farkas.combo (qs.map fun q => (q.1, q.2.a, 0))
  nodeLow Q.ops tab st L.slopes Q.ops.size o.2 (o.1.map (- ·)).toArray (e.1.map (- ·)).toArray

/-- The check of an `Obl`. For `any`, an input that breaks every claim makes the weighted sum at
most 0, and below 0 if a claim that is not strict has a weight above 0. -/
def oblOk (Q : Query) (tab : Array IRows) (o : Obl) : Bool :=
  match o.claim with
  | some k =>
    let cd := Q.claims.getD k ([], 0)
    decide (0 ≤ claimLow Q tab o.st o.leaf cd.1 cd.2)
  | none =>
    let r := anyLow Q tab o.st o.leaf
    o.leaf.weights.all (fun w => decide (0 ≤ w)) &&
      (decide (0 < r) || (decide (0 ≤ r) &&
        (o.leaf.weights.zip Q.any).any fun q => decide (0 < q.1) && !q.2.strict))

/-- What a tree asks to check. -/
def obls (ar : Arith) (Q : Query) (tab : Array IRows) : State → Tree → List Obl
  | st, .leaf ls =>
    if Q.any.isEmpty then (List.range Q.claims.length).map fun k => ⟨st, some k, ls.getD k {}⟩
    else [⟨st, none, ls.getD 0 {}⟩]
  | st, .split i j v t0 t1 =>
    let lu := nodeB st.bs i
    obls ar Q tab (cutAt ar Q.ops i j (at0 lu.1 j, v) st) t0 ++
      obls ar Q tab (cutAt ar Q.ops i j (v, at0 lu.2 j) st) t1
  | st, .ranges t sl => obls ar Q tab (ranges ar Q.ops tab sl st) t

/-- The parts of a tree under its first splits, with what is known there: they are independent, and
checked on several cores. -/
def parts (ar : Arith) (Q : Query) : State → Tree → List (State × Tree)
  | st, .split i j v t0 t1 =>
    let lu := nodeB st.bs i
    parts ar Q (cutAt ar Q.ops i j (at0 lu.1 j, v) st) t0 ++
      parts ar Q (cutAt ar Q.ops i j (v, at0 lu.2 j) st) t1
  | st, t => [(st, t)]

/-- **The check** of a network computed as `ar` says: the graph is well formed, every operation
meets its conditions on the boxes, and every leaf passes (on several cores). -/
def checkWith (ar : Arith) (Q : Query) (t : Tree) : Bool :=
  let tab := tabOf Q.ops
  match forward ar Q.ops tab Q.lo Q.hi Q.ops.size with
  | none => false
  | some st =>
    wellFormed Q.ops && Q.ops.all (·.fits st.bs) &&
      (Par.map 1 (fun p => Par.all (oblOk Q tab) (obls ar Q tab p.1 p.2)) (parts ar Q st t)).all id

/-- **The check** for the network over the real numbers. -/
def check (Q : Query) (t : Tree) : Bool := checkWith exactA Q t

end GraphProof

end NeuralNet

end Englib
