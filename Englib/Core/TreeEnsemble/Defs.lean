/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Float.Error.Defs

/-!
# Ensembles of decision trees: definitions

The definitions of `Englib.Core.TreeEnsemble` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace TreeEnsemble

open _root_.Englib.Float (Fmt qabs powUp)

/-! ### The model -/

/-- How a tree compares an input `v` with a threshold `c`: it goes left when `v < c` (`lt`), or
when `v ≤ c` (`le`). -/
inductive Law where
  /-- Left when the input is below the threshold. -/
  | lt
  /-- Left when the input is at most the threshold. -/
  | le
  deriving DecidableEq, Repr, Inhabited

/-- A decision tree over tables of thresholds, the *cuts* of each input. -/
inductive Tree where
  /-- A leaf and its value. -/
  | leaf (v : Rat)
  /-- A test of input `j` against its cut number `k`; a missing input goes left if `ml`. -/
  | node (j k : Nat) (ml : Bool) (l r : Tree)
  deriving Repr, Inhabited

/-- An ensemble: output `c` is `(base c + Σ (the values of its trees)) / divisor`. -/
structure Model where
  /-- How inputs are compared with cuts. -/
  law : Law
  /-- The cuts of each input, increasing. -/
  cuts : Array (Array Rat)
  /-- The base value of each output. -/
  base : Array Rat
  /-- What the sum is divided by (1 for boosting, the number of trees for an average). -/
  divisor : Nat
  /-- The trees, each with the output it adds to. -/
  trees : List (Nat × Tree)

/-- Whether missing values are allowed for an input. -/
inductive Missing where
  /-- The input is always a number. -/
  | never
  /-- The input is a number in the range, or missing. -/
  | may
  /-- The input is always missing. -/
  | always
  deriving DecidableEq, Repr, Inhabited

/-- The values an input may take: numbers between two ends (`none`: no end), or missing. -/
structure Range where
  /-- The lower end. -/
  lo : Option Rat
  /-- The upper end. -/
  hi : Option Rat
  /-- Whether the input may be missing. -/
  miss : Missing
  deriving Repr, Inhabited

/-! ### Places: an input as the number of cuts it has passed -/

/-- `v` goes left at the cut `c`, for fractions. -/
def Law.leftQ : Law → Rat → Rat → Bool
  | .lt, v, c => decide (v < c)
  | .le, v, c => decide (v ≤ c)

/-- The place of a fraction among the cuts `cs`: how many send it right. -/
def rankQ (law : Law) (cs : Array Rat) (q : Rat) : Nat :=
  cs.toList.countP fun c => !law.leftQ q c

/-- Whether an input at the place `v` (`none`: missing) goes left at cut `k`. -/
def goes (k : Nat) (ml : Bool) : Option Nat → Bool
  | none => ml
  | some m => decide (m ≤ k)

/-- The value of a tree at given places. -/
def Tree.at (n : Nat → Option Nat) : Tree → Rat
  | .leaf v => v
  | .node j k ml l r => if goes k ml (n j) then l.at n else r.at n

/-- A set of places of one input: `lo` to `hi`, and missing if `miss`. -/
structure Dom where
  /-- The first place. -/
  lo : Nat
  /-- The last place. -/
  hi : Nat
  /-- Whether the input may be missing. -/
  miss : Bool
  deriving Repr, Inhabited

/-- Some place of the set may go left at cut `k`. -/
def Dom.canL (d : Dom) (k : Nat) (ml : Bool) : Bool :=
  (decide (d.lo ≤ d.hi) && decide (d.lo ≤ k)) || (d.miss && ml)

/-- Some place of the set may go right at cut `k`. -/
def Dom.canR (d : Dom) (k : Nat) (ml : Bool) : Bool :=
  (decide (d.lo ≤ d.hi) && decide (k < d.hi)) || (d.miss && !ml)

/-- The places of the set that go left at cut `k`. -/
def Dom.left (d : Dom) (k : Nat) (ml : Bool) : Dom := ⟨d.lo, min d.hi k, d.miss && ml⟩

/-- The places of the set that go right at cut `k`. -/
def Dom.right (d : Dom) (k : Nat) (ml : Bool) : Dom := ⟨max d.lo (k + 1), d.hi, d.miss && !ml⟩

/-- The places of a range among the cuts of its input. -/
def Range.dom (law : Law) (cs : Array Rat) (r : Range) : Dom :=
  match r.miss with
  | .always => ⟨1, 0, true⟩
  | m => ⟨(r.lo.map (rankQ law cs)).getD 0, (r.hi.map (rankQ law cs)).getD cs.size, m == .may⟩

/-- The places of every input in its range. -/
def doms (M : Model) (box : Array Range) : Array Dom :=
  box.mapIdx fun j r => r.dom M.law (M.cuts.getD j #[])

/-! ### Trees restricted to a box -/

/-- The tree without the branches that no place of the box `B` reaches. -/
def Tree.prune : Tree → Array Dom → Tree
  | .leaf v, _ => .leaf v
  | .node j k ml l r, B =>
    match B[j]? with
    | none => .node j k ml (l.prune B) (r.prune B)
    | some d =>
      match d.canL k ml, d.canR k ml with
      | true, false => l.prune B
      | false, true => r.prune B
      | _, _ => .node j k ml (l.prune (B.set! j (d.left k ml))) (r.prune (B.set! j (d.right k ml)))

/-- A tree whose leaves are natural numbers, each node with a bound of the leaves below it. -/
inductive ITree where
  /-- A leaf. -/
  | leaf (v : Nat)
  /-- A test, `m` at least every leaf below. -/
  | node (m j k : Nat) (ml : Bool) (l r : ITree)
  deriving Inhabited

/-- The bound of the leaves. -/
def ITree.top : ITree → Nat
  | .leaf v => v
  | .node m _ _ _ _ _ => m

/-- A test, with its bound computed. -/
def ITree.mk (j k : Nat) (ml : Bool) (l r : ITree) : ITree :=
  .node (max l.top r.top) j k ml l r

/-- The value at given places. -/
def ITree.at (n : Nat → Option Nat) : ITree → Nat
  | .leaf v => v
  | .node _ j k ml l r => if goes k ml (n j) then l.at n else r.at n

/-- The tree when input `j` lies in `d`. -/
def ITree.cut (j : Nat) (d : Dom) : ITree → ITree
  | .leaf v => .leaf v
  | .node _ i k ml l r =>
    if i = j then
      match d.canL k ml, d.canR k ml with
      | true, false => l.cut j d
      | false, true => r.cut j d
      | _, _ => .mk i k ml (l.cut j d) (r.cut j d)
    else .mk i k ml (l.cut j d) (r.cut j d)

/-- Every tree of the list when input `j` lies in `d`; those left with one value go to the
number `acc`. -/
def cutAll (j : Nat) (d : Dom) : List ITree → Nat → List ITree × Nat
  | [], acc => ([], acc)
  | t :: ts, acc =>
    match t.cut j d with
    | .leaf v => cutAll j d ts (acc + v)
    | t' => let r := cutAll j d ts acc; (t' :: r.1, r.2)

/-- `acc` plus the largest leaf of each tree. -/
def topSum : List ITree → Nat → Nat
  | [], acc => acc
  | t :: ts, acc => topSum ts (acc + t.top)

/-! ### Proofs by splits -/

/-- A proof that a sum of trees is at most a number: a leaf (the largest leaves suffice), or a
split of the box at cut `k` of input `j` (missing values left if `ml`). -/
inductive Splits where
  /-- The sum of the largest leaves is small enough. -/
  | leaf
  /-- The two sides of a cut. -/
  | split (j k : Nat) (ml : Bool) (l r : Splits)
  deriving Repr, Inhabited

/-- **The check of a proof by splits**: `acc` plus the sum of the trees is at most `b` in `B`. -/
def Splits.check : Splits → Array Dom → List ITree → Nat → Nat → Bool
  | .leaf, _, ts, acc, b => decide (topSum ts acc ≤ b)
  | .split j k ml p q, B, ts, acc, b =>
    match B[j]? with
    | none => false
    | some d =>
      let dl := d.left k ml
      let dr := d.right k ml
      let tl := cutAll j dl ts acc
      let tr := cutAll j dr ts acc
      p.check (B.set! j dl) tl.1 tl.2 b && q.check (B.set! j dr) tr.1 tr.2 b

/-- `x` in units of `1 / S`, rounded up. -/
def up (S : Nat) (x : Rat) : Int := (x * (S : Rat)).ceil

/-- The least leaf of `w · t`, in units of `1 / S`, rounded up. -/
def Tree.least (S : Nat) (w : Rat) : Tree → Int
  | .leaf v => up S (w * v)
  | .node _ _ _ l r => min (l.least S w) (r.least S w)

/-- The leaves of `w · t` in units of `1 / S`, rounded up, above `m`. -/
def Tree.toI (S : Nat) (w : Rat) (m : Int) : Tree → ITree
  | .leaf v => .leaf (up S (w * v) - m).toNat
  | .node j k ml l r => .mk j k ml (l.toI S w m) (r.toI S w m)

/-- The weighted trees with natural leaves, and the sum of what was taken off. -/
def toIs (S : Nat) : List (Rat × Tree) → List ITree × Int
  | [] => ([], 0)
  | (w, t) :: ts =>
    let m := t.least S w
    let r := toIs S ts
    (t.toI S w m :: r.1, m + r.2)

/-- The largest number of units of `1 / S` at most `β` (below it if `strict`). -/
def units (S : Nat) (β : Rat) (strict : Bool) : Int :=
  if strict then (β * (S : Rat)).ceil - 1 else (β * (S : Rat)).floor

/-- **The check that `Σ w · t ≤ β`** (`<` if `strict`) for every place in `B`, by splits, in
units of `1 / S`. -/
def boundOk (S : Nat) (B : Array Dom) (ts : List (Rat × Tree)) (β : Rat) (strict : Bool)
    (p : Splits) : Bool :=
  let q := toIs S ts
  let b := units S β strict - q.2
  decide (0 < S) && decide (0 ≤ b) && p.check B q.1 0 b.toNat

/-- The least common denominator of the leaves of `w · t`, times `D`. -/
def Tree.dens (w : Rat) : Tree → Nat → Nat
  | .leaf v, D => let d := (w * v).den; if D % d = 0 then D else Nat.lcm D d
  | .node _ _ _ l r, D => r.dens w (l.dens w D)

/-- The largest absolute value of the leaves. -/
def Tree.size : Tree → Rat
  | .leaf v => qabs v
  | .node _ _ _ l r => max l.size r.size

/-- Sums below `2 ^ smallBits` stay in one machine word (a natural number of the runtime is held
in 63 bits). Only speed depends on it. -/
def smallBits : Nat := 62

/-- A unit for the leaves: their least common denominator, which makes the check exact; or, unless
`exact`, a power of two when the numbers would not fit in a machine word. The proof does not
depend on the choice. -/
def unitFor (exact : Bool) (ts : List (Rat × Tree)) : Nat :=
  let D := ts.foldl (fun D p => p.2.dens p.1 D) 1
  if exact then D else
    let T := 2 * ts.foldl (fun s p => s + (qabs p.1 * p.2.size).ceil.toNat) 1
    if D * T < 2 ^ smallBits then D else 2 ^ (smallBits - (T.log2 + 1))

/-! ### Trends: what happens when an input passes one cut -/

/-- The tree with input `j` a number at the place `m`. -/
def Tree.fix (j m : Nat) : Tree → Tree
  | .leaf v => .leaf v
  | .node i k ml l r =>
    if i = j then (if m ≤ k then l.fix j m else r.fix j m)
    else .node i k ml (l.fix j m) (r.fix j m)

/-- The leaves `v` of a tree replaced by `a − v`. -/
def Tree.from (a : Rat) : Tree → Tree
  | .leaf v => .leaf (a - v)
  | .node j k ml l r => .node j k ml (l.from a) (r.from a)

/-- The difference of two trees in the box `B`, as one tree: the second is grafted at the leaves
of the first, without the branches that cannot be reached. -/
def Tree.sub : Tree → Tree → Array Dom → Tree
  | .leaf v, b, B => (b.prune B).from v
  | .node j k ml l r, b, B =>
    match B[j]? with
    | none => .node j k ml (l.sub b B) (r.sub b B)
    | some d =>
      match d.canL k ml, d.canR k ml with
      | true, false => l.sub b B
      | false, true => r.sub b B
      | _, _ => .node j k ml (l.sub b (B.set! j (d.left k ml))) (r.sub b (B.set! j (d.right k ml)))

/-- The value of a tree with input `j` at the place `m` minus its value at `m + 1`, as a tree;
`none` when it has no such cut, so that nothing changes. -/
def Tree.diff (B : Array Dom) (j m : Nat) : Tree → Option Tree
  | .leaf _ => none
  | .node i k ml l r =>
    if i = j then
      if m < k then l.diff B j m
      else if k < m then r.diff B j m
      else some ((l.fix j m).sub (r.fix j (m + 1)) B)
    else
      match l.diff B j m, r.diff B j m with
      | none, none => none
      | a, b => some (.node i k ml (a.getD (.leaf 0)) (b.getD (.leaf 0)))

/-- Every leaf `v` has `w · v ≤ 0`. -/
def Tree.nonpos (w : Rat) : Tree → Bool
  | .leaf v => decide (w * v ≤ 0)
  | .node _ _ _ l r => l.nonpos w && r.nonpos w

/-- The changes of the weighted trees when input `j` passes from the place `m` to `m + 1`. -/
def steps (B : Array Dom) (j m : Nat) (ts : List (Rat × Tree)) : List (Rat × Tree) :=
  ts.filterMap fun p => (p.2.diff B j m).map fun t => (p.1, t)

/-- **The check of a trend**: passing the cut `m` of input `j` never raises `Σ w · t`; `how` is
the proof by splits, or `none` if each tree alone must not rise. -/
def stepOk (B : Array Dom) (j : Nat) (ts : List (Rat × Tree)) (m : Nat) (how : Option Splits) :
    Bool :=
  let ds := steps B j m ts
  match how with
  | none => ds.all fun p => p.2.nonpos p.1
  | some p => boundOk (unitFor true ds) B ds 0 false p

/-! ### Rounding and the base value -/

/-- The largest leaf, or 0. -/
def Tree.pos : Tree → Rat
  | .leaf v => max v 0
  | .node _ _ _ l r => max l.pos r.pos

/-- The largest opposite of a leaf, or 0. -/
def Tree.neg : Tree → Rat
  | .leaf v => max (-v) 0
  | .node _ _ _ l r => max l.neg r.neg

/-- The error of a sum of `n + 1` terms whose positive and negative parts are at most `M`, in the
format `F`, in any order; `none` if it may overflow or has too many terms for the format. -/
def sumErr (F : Fmt) (n : Nat) (M : Rat) : Option Rat :=
  let P := powUp F n
  if 0 ≤ F.u ∧ 0 ≤ F.eta ∧ (n : Rat) * F.u < 1 ∧ P * (M + n * F.eta) ≤ F.max then
    some ((P - 1) * M + n * P * F.eta)
  else none

/-- A bound on the error of an output `(b + Σ leaves) / D` as run (`F = none`: exact arithmetic),
where the base is within `e` of `b` and the trees are `ts`; `none` if it may overflow. -/
def outErr (F : Option Fmt) (D : Nat) (b e : Rat) (ts : List Tree) : Option Rat :=
  match F with
  | none => some (e / D)
  | some F =>
    let M := max (max b 0 + (ts.map Tree.pos).sum) (max (-b) 0 + (ts.map Tree.neg).sum) + e
    (sumErr F ts.length M).bind fun E =>
      if D = 1 then some (e + E)
      else if (M + E) / D ≤ F.max then some ((e + E) / D + (F.u * ((M + E) / D) + F.eta))
      else none

/-! ### The whole model -/

/-- The cuts are increasing. -/
def increasing : List Rat → Bool
  | a :: b :: l => decide (a < b) && increasing (b :: l)
  | _ => true

/-- Every test of the tree names a cut of the table. -/
def Tree.ok (cuts : Array (Array Rat)) : Tree → Bool
  | .leaf _ => true
  | .node j k _ l r =>
    (match cuts[j]? with
      | some cs => decide (k < cs.size)
      | none => false) && l.ok cuts && r.ok cuts

/-- A well-formed model. -/
def Model.ok (M : Model) : Bool :=
  decide (0 < M.divisor) && M.cuts.all (fun cs => increasing cs.toList) &&
    M.trees.all fun p => decide (p.1 < M.base.size) && p.2.ok M.cuts

/-- The trees restricted to a box. -/
def Model.pruned (M : Model) (B : Array Dom) : List (Nat × Tree) :=
  M.trees.map fun p => (p.1, p.2.prune B)

/-- The trees with their weights in `Σ w c · output c`, without those of weight 0. -/
def weigh (D : Nat) (w : Array Rat) (ts : List (Nat × Tree)) : List (Rat × Tree) :=
  ts.filterMap fun p => if w.getD p.1 0 = 0 then none else some (w.getD p.1 0 / D, p.2)

/-- The errors of every output as run: `e` bounds the error of each base value. -/
def errors (F : Option Fmt) (M : Model) (e : Array Rat) (ts : List (Nat × Tree)) :
    List (Option Rat) :=
  (List.range M.base.size).map fun c =>
    outErr F M.divisor (M.base.getD c 0) (e.getD c 0)
      ((ts.filter fun p => p.1 = c).map Prod.snd)

/-- `Σ |w c| · error c`. -/
def slack (w : Array Rat) (errs : Array Rat) : Rat :=
  ((List.range errs.size).map fun c => qabs (w.getD c 0) * errs.getD c 0).sum

/-- What the trees may add for `Σ w c · output c ≤ bound` to hold as run: the bound less the base
values and the errors. -/
def room (M : Model) (errs : Array Rat) (w : Array Rat) (bound : Rat) : Rat :=
  bound - ((List.range M.base.size).map fun c => w.getD c 0 * (M.base.getD c 0 / M.divisor)).sum -
    slack w errs

/-- A claim `Σ w c · output c ≤ bound` (`<` if `strict`), and its proof. -/
structure Claim where
  /-- The weights of the outputs. -/
  w : Array Rat
  /-- The bound. -/
  bound : Rat
  /-- Whether the inequality is strict. -/
  strict : Bool
  /-- The proof. -/
  proof : Splits

/-- The check of a claim, `ts` the trees restricted to the box. -/
def Claim.ok (M : Model) (B : Array Dom) (ts : List (Nat × Tree)) (errs : Array Rat)
    (C : Claim) : Bool :=
  let ws := weigh M.divisor C.w ts
  boundOk (unitFor false ws) B ws (room M errs C.w C.bound) C.strict C.proof

/-- A trend: raising input `j` never lowers `Σ w c · output c` by more than `tol`, the room for
rounding (0 in exact arithmetic). -/
structure Trend where
  /-- The input. -/
  j : Nat
  /-- The weights of the outputs. -/
  w : Array Rat
  /-- The room for rounding. -/
  tol : Rat
  /-- Whether each tree alone follows the trend. -/
  each : Bool
  /-- The proofs of the cuts that need splits. -/
  proofs : List (Nat × Splits)

/-- How the trend is proved at the cut `m`. -/
def Trend.how (T : Trend) (m : Nat) : Option Splits :=
  if T.each then none else some ((T.proofs.lookup m).getD .leaf)

/-- The check of a trend: at every cut of input `j` inside the box. -/
def Trend.ok (B : Array Dom) (D : Nat) (ts : List (Nat × Tree)) (errs : Array Rat) (T : Trend) :
    Bool :=
  match B[T.j]? with
  | none => false
  | some d =>
    let ws := weigh D T.w ts
    (decide (2 * slack T.w errs ≤ T.tol) || T.each) &&
      (List.range' d.lo (d.hi - d.lo)).all fun m => stepOk B T.j ws m (T.how m)

/-- **The check of a certificate**: the model is well formed, `errs` bounds the error of each
output as run, and every claim and trend passes, on the trees restricted to the box. -/
def Model.check (M : Model) (F : Option Fmt) (e : Array Rat) (box : Array Range)
    (errs : Array Rat) (claims : List Claim) (trends : List Trend) : Bool :=
  let B := doms M box
  let ts := M.pruned B
  M.ok && decide (errors F M e ts = errs.toList.map some) &&
    claims.all (fun C => C.ok M B ts errs) && trends.all fun T => T.ok B M.divisor ts errs

end TreeEnsemble

end Englib
