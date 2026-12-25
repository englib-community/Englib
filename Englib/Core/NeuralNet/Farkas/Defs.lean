/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Defs
public import Englib.Core.Parallel.Defs

/-!
# A property of a ReLU network proved by case splits and Farkas multipliers: definitions

The definitions of `Englib.Core.NeuralNet.Farkas` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace Farkas

/-- A variable of the network: `(2ℓ, j)` is input `j` of layer `ℓ` (for `ℓ ≥ 1`, the output of
the ReLU of layer `ℓ − 1`), `(2ℓ + 1, j)` is output `j` of the affine map of layer `ℓ`. -/
abbrev Key := Nat × Nat

/-- The order of variables used to bring equal ones together. -/
def keyLe (a b : Key) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)

/-- A linear form `Σ c · V(key) + const`, with its terms in any order (a key may repeat). -/
structure Form where
  /-- The terms: a variable and its coefficient. -/
  coef : List (Key × Rat)
  /-- The constant. -/
  const : Rat

/-- `Σ c · V(key)` over a list of terms. -/
def evalTerms (V : Key → Rat) (L : List (Key × Rat)) : Rat := (L.map fun p => p.2 * V p.1).sum

/-- The value of a form for the values `V` of the variables. -/
def Form.eval (f : Form) (V : Key → Rat) : Rat := evalTerms V f.coef + f.const

/-- Merge neighbouring terms with the same variable into one. -/
def combine : List (Key × Rat) → List (Key × Rat)
  | p :: q :: r => if p.1 = q.1 then combine ((p.1, p.2 + q.2) :: r) else p :: combine (q :: r)
  | l => l
termination_by l => l.length

/-- The least value of a list of terms when each variable lies in its interval `B key`. -/
def lowTerms (B : Key → Rat × Rat) (L : List (Key × Rat)) : Rat :=
  (L.map fun p => if 0 ≤ p.2 then p.2 * (B p.1).1 else p.2 * (B p.1).2).sum

/-- A lower bound of a form over the intervals `B`: its terms sorted by variable and merged (so
that opposite coefficients of one variable cancel), each bounded at the end of its interval. -/
def Form.low (B : Key → Rat × Rat) (f : Form) : Rat :=
  lowTerms B (combine (f.coef.mergeSort fun a b => keyLe a.1 b.1)) + f.const

/-- The input of each layer, for the network input `x`: `x`, then the ReLU of each affine map but
the last. -/
def ins : List Layer → List Rat → List (List Rat)
  | [], _ => []
  | [_], x => [x]
  | L :: Ls, x => x :: ins Ls (relu (affine L x))

/-- Intervals for the input of each layer, by interval propagation from the box `[l, u]`. -/
def insB : List Layer → List Rat → List Rat → List (List Rat × List Rat)
  | [], _, _ => []
  | [_], l, u => [(l, u)]
  | L :: Ls, l, u => (l, u) :: insB Ls (relu (affLo L l u)) (relu (affHi L l u))

/-- A query: the network, the input box `[lo, hi]`, and the claim `c · y ≤ d` on its output `y`
for every input in the box. -/
structure Query where
  /-- The network. -/
  net : List Layer
  /-- Lower ends of the input box. -/
  lo : List Rat
  /-- Upper ends of the input box. -/
  hi : List Rat
  /-- The weights of the outputs in the claim. -/
  c : List Rat
  /-- The bound of the claim. -/
  d : Rat

/-- One of several claims of which at least one must hold: `a · x + c · y ≤ d` for the input `x`
and the output `y` (`<` when `strict`). -/
structure AnyClaim where
  /-- The weights of the inputs (none by default: a claim on the output alone). -/
  a : List Rat := []
  /-- The weights of the outputs. -/
  c : List Rat
  /-- The bound. -/
  d : Rat
  /-- Whether the inequality is strict. -/
  strict : Bool := false
  deriving Inhabited

/-- The claim holds for the input `x` and the output `y`. -/
def AnyClaim.Holds (v : AnyClaim) (x y : List Rat) : Prop :=
  if v.strict then dot v.a x + dot v.c y < v.d else dot v.a x + dot v.c y ≤ v.d

/-- What a query may add to the box and the claim: linear constraints `A x ≤ b` on the input
(row `i` of `A` with entry `i` of `b`; the input set is then the box cut by this polytope), and
further claims `c' · y ≤ d'` that must hold as well (a conjunction). Or `any`, a list of claims
of which every input must meet at least one (a disjunction); it then replaces the claim of the
query and the further ones. The default adds nothing. -/
structure Extra where
  /-- The rows `a_i` of the input constraints `a_i · x ≤ b_i`. -/
  A : List (List Rat) := []
  /-- The right-hand sides `b_i` of the input constraints. -/
  b : List Rat := []
  /-- Further claims `(c', d')`, each `c' · y ≤ d'`. -/
  more : List (List Rat × Rat) := []
  /-- If not empty, the claims of which at least one must hold, in place of all the others. -/
  any : List AnyClaim := []

/-- The input `x` meets the constraints `a_i · x ≤ b_i` (for each `i` with both a row and a
right-hand side). -/
def InPoly (A : List (List Rat)) (b : List Rat) (x : List Rat) : Prop :=
  ∀ i, i < A.length → i < b.length → dot (A.getD i []) x ≤ b.getD i 0

/-- The claims of a query that must all hold: `c · y ≤ d` first, then the further ones. None
when the query is on at least one of the claims `X.any`. -/
def claims (Q : Query) (X : Extra) : List (List Rat × Rat) :=
  if X.any.isEmpty then (Q.c, Q.d) :: X.more else []

/-- A table of intervals, one per variable: `B[i][j]` is that of variable `(i, j)`. -/
abbrev Bounds := Array (Array (Rat × Rat))

/-- The interval of a variable in a table; `[0, 0]` outside it. -/
def Bounds.get (B : Bounds) (k : Key) : Rat × Rat := (B.getD k.1 #[]).getD k.2 (0, 0)

/-- The table with the interval of variable `k` replaced (unchanged if `k` is outside it). -/
def Bounds.put (B : Bounds) (k : Key) (p : Rat × Rat) : Bounds :=
  B.modify k.1 (·.setIfInBounds k.2 p)

/-- The intersection of two intervals. -/
def meet (p q : Rat × Rat) : Rat × Rat := (max p.1 q.1, min p.2 q.2)

/-- The intervals at the root of a proof: the input box, then interval propagation, layer by
layer (`(2ℓ, ·)`: the inputs of layer `ℓ`; `(2ℓ + 1, ·)`: its affine outputs). -/
def initB (Q : Query) : Bounds :=
  Array.ofFn (n := 2 * Q.net.length) fun i =>
    let lu := (insB Q.net Q.lo Q.hi).getD (i.val / 2) ([], [])
    if i.val % 2 = 0 then (lu.1.zip lu.2).toArray
    else
      let L := Q.net.getD (i.val / 2) default
      ((affLo L lu.1 lu.2).zip (affHi L lu.1 lu.2)).toArray

/-- A query with its tables computed once, for quick look-ups. -/
structure Prep where
  /-- The query. -/
  Q : Query
  /-- The input constraints and further claims. -/
  X : Extra
  /-- The rows of the input constraints. -/
  conA : Array (List Rat)
  /-- The right-hand sides of the input constraints. -/
  conB : Array Rat
  /-- The claims. -/
  cl : Array (List Rat × Rat)
  /-- The claims of which at least one must hold (empty: the claims `cl` must all hold). -/
  any : Array AnyClaim
  /-- The weight rows of each layer. -/
  rows : Array (Array (List Rat))
  /-- The biases of each layer. -/
  bias : Array (Array Rat)
  /-- The intervals at the root. -/
  B0 : Bounds

/-- The tables of a query, with its input constraints and further claims (none by default). -/
def prep (Q : Query) (X : Extra := {}) : Prep :=
  { Q := Q, X := X, conA := X.A.toArray, conB := X.b.toArray, cl := (claims Q X).toArray,
    any := X.any.toArray,
    rows := (Q.net.map fun L => L.W.toArray).toArray,
    bias := (Q.net.map fun L => L.b.toArray).toArray, B0 := initB Q }

namespace Prep

variable (P : Prep)

/-- The number of layers. -/
def nL : Nat := P.Q.net.length

/-- Weight row `j` of layer `ℓ`. -/
def row (ℓ j : Nat) : List Rat := (P.rows.getD ℓ #[]).getD j []

/-- Bias `j` of layer `ℓ`. -/
def bi (ℓ j : Nat) : Rat := (P.bias.getD ℓ #[]).getD j 0

/-- The number of outputs of layer `ℓ` (rows that have a bias). -/
def nOut (ℓ : Nat) : Nat := min (P.rows.getD ℓ #[]).size (P.bias.getD ℓ #[]).size

/-- The number of input constraints (those with both a row and a right-hand side). -/
def nCon : Nat := min P.conA.size P.conB.size

end Prep

/-- The table narrowed by the fact that variable `k` lies in `p`. When `k` is the affine output
`z` of a hidden neuron, the interval of `a = max(0, z)` is narrowed too. -/
def narrow (P : Prep) (B : Bounds) (k : Key) (p : Rat × Rat) : Bounds :=
  let q := meet (B.get k) p
  let B1 := B.put k q
  if k.1 % 2 = 1 ∧ k.1 / 2 + 1 < P.nL then
    B1.put (k.1 + 1, k.2) (meet (B1.get (k.1 + 1, k.2)) (max q.1 0, max q.2 0))
  else B1

/-- The terms `−w_i · V(k, i₀ + i)` of a weight row. -/
def terms (k : Nat) : Nat → List Rat → List (Key × Rat)
  | _, [] => []
  | i, w :: ws => ((k, i), -w) :: terms k (i + 1) ws

/-- The affine map of layer `ℓ`, output `j`: `z − W_j · x − b_j`, which is 0. -/
def affForm (P : Prep) (ℓ j : Nat) : Form :=
  ⟨((2 * ℓ + 1, j), 1) :: terms (2 * ℓ) 0 (P.row ℓ j), -P.bi ℓ j⟩

/-- `a − z` for neuron `j` of layer `ℓ` (`a = max(0, z)`): at least 0, and 0 when active. -/
def reluForm (ℓ j : Nat) : Form := ⟨[((2 * ℓ + 2, j), 1), ((2 * ℓ + 1, j), -1)], 0⟩

/-- The triangle `u (z − l) / (u − l) − a`, at least 0 when `l ≤ z ≤ u` and `l < 0 < u`. -/
def triForm (l u : Rat) (ℓ j : Nat) : Form :=
  let s := u / (u - l)
  ⟨[((2 * ℓ + 1, j), s), ((2 * ℓ + 2, j), -1)], -(s * l)⟩

/-- Input constraint `i`: `b_i − a_i · x`, at least 0 on the input set. -/
def conForm (P : Prep) (i : Nat) : Form := ⟨terms 0 0 (P.conA.getD i []), P.conB.getD i 0⟩

/-- Claim `i` of `any` as a form: `d − a · x − c · y`, at least 0 when the claim holds. -/
def claimForm (P : Prep) (i : Nat) : Form :=
  let v := P.any.getD i default
  ⟨terms (2 * (P.nL - 1) + 1) 0 v.c ++ terms 0 0 v.a, v.d⟩

/-- A multiplier: `(kind, ℓ, j, m)`. -/
abbrev Entry := Nat × Nat × Nat × Rat

/-- The fact named by a multiplier `(kind, ℓ, j, m)` with its multiplier, if it may be used with
it under the intervals `B` (`[l, u]` that of `z`): kind 0, the affine map (any sign); 1,
`a ≥ z` (`m ≥ 0`); 2, the triangle (`m ≥ 0`, and `l < 0 < u`); 3, `a = z` (any sign; `l ≥ 0`);
4, input constraint `j` (`ℓ = 0`, `m ≥ 0`); 5, claim `j` of `any` is broken, `a · x + c · y ≥ d`
(`ℓ = 0`, `m ≥ 0`): the proof that at least one of the claims holds is by contradiction, so every
leaf and lemma may suppose that none does. Kinds 1 to 3 need a hidden neuron. -/
def entryForm (P : Prep) (B : Bounds) (e : Entry) : Option (Rat × Form) :=
  let kd := e.1
  let ℓ := e.2.1
  let j := e.2.2.1
  let m := e.2.2.2
  let lu := B.get (2 * ℓ + 1, j)
  if kd = 0 then
    if ℓ < P.nL ∧ j < P.nOut ℓ then some (m, affForm P ℓ j) else none
  else if kd = 1 then
    if ℓ + 1 < P.nL ∧ 0 ≤ m then some (m, reluForm ℓ j) else none
  else if kd = 2 then
    if ℓ + 1 < P.nL ∧ 0 ≤ m ∧ lu.1 < 0 ∧ 0 < lu.2 then some (m, triForm lu.1 lu.2 ℓ j)
    else none
  else if kd = 3 then
    if ℓ + 1 < P.nL ∧ 0 ≤ lu.1 then some (m, reluForm ℓ j) else none
  else if kd = 4 then
    if 0 < P.nL ∧ ℓ = 0 ∧ j < P.nCon ∧ 0 ≤ m then some (m, conForm P j) else none
  else if kd = 5 then
    if 0 < P.nL ∧ ℓ = 0 ∧ j < P.any.size ∧ 0 ≤ m then some (-m, claimForm P j) else none
  else none

/-- Claim `i` as a form: `d − c · y`, where `y` is the output of the last layer. -/
def target (P : Prep) (i : Nat) : Form :=
  let cd := P.cl.getD i ([], 0)
  ⟨terms (2 * (P.nL - 1) + 1) 0 cd.1, cd.2⟩

/-- A bound on variable `k` as a form: `v − V k` (`upper`) or `V k − v`. -/
def boundForm (k : Key) (upper : Bool) (v : Rat) : Form :=
  if upper then ⟨[(k, -1)], v⟩ else ⟨[(k, 1)], -v⟩

/-- The rest `t − Σ m · fact` of a form `t`, given the facts with their multipliers. -/
def rest (t : Form) (fs : List (Rat × Form)) : Form :=
  ⟨t.coef ++ fs.flatMap (fun q => q.2.coef.map fun p => (p.1, -q.1 * p.2)),
    t.const - (fs.map fun q => q.1 * q.2.const).sum⟩

/-- A Farkas proof that the form `t` is at least 0: every multiplier names a fact that may be
used under the intervals `B`, and the rest is at least 0 over them. -/
def leafOk (P : Prep) (B : Bounds) (t : Form) (es : List Entry) : Bool :=
  match es.mapM (entryForm P B) with
  | none => false
  | some fs => decide (0 ≤ (rest t fs).low B.get)

/-- A multiplier that makes a sum of facts positive, and not only at least 0: a positive one on a
broken claim that is not strict (`a · x + c · y ≤ d` is broken only by `> d`). -/
def breaks (P : Prep) (e : Entry) : Bool :=
  e.1 == 5 && decide (0 < e.2.2.2) && !(P.any.getD e.2.2.1 default).strict

/-- A Farkas proof that no input breaks every claim of `any` under the intervals `B`: the facts
with their multipliers add up to at most 0 over the intervals, although each is at least 0, and
either the sum is below 0 or one of its facts is above 0 (`breaks`). -/
def noneOk (P : Prep) (B : Bounds) (es : List Entry) : Bool :=
  match es.mapM (entryForm P B) with
  | none => false
  | some fs =>
    let r := (rest ⟨[], 0⟩ fs).low B.get
    decide (0 < r) || (decide (0 ≤ r) && es.any (breaks P))

/-- A proof tree. -/
inductive PTree where
  /-- A leaf: multipliers proving the claim (the first one; the others with nothing). -/
  | leaf (es : List Entry)
  /-- A leaf: multipliers proving each claim, in order. -/
  | leaves (ess : List (List Entry))
  /-- A case split on variable `k`: `V k ≤ v`, then `V k ≥ v` (a neuron's phases for `v = 0`). -/
  | split (k : Key) (v : Rat) (below above : PTree)
  /-- A lemma: multipliers proving `V k ≤ v` (`upper`) or `V k ≥ v`, used in the subtree. -/
  | lemma (k : Key) (upper : Bool) (v : Rat) (es : List Entry) (next : PTree)

/-- The interval `V k ≤ v` (`upper`) or `V k ≥ v`, with the other end from `B`. -/
def side (B : Bounds) (k : Key) (upper : Bool) (v : Rat) : Rat × Rat :=
  if upper then ((B.get k).1, v) else (v, (B.get k).2)

/-- Something to check: at some intervals, multipliers that prove a form at least 0, or (`none`)
that no input there breaks every claim of `any`. -/
abbrev Obl := Bounds × Option Form × List Entry

/-- The check of an `Obl`. -/
def oblOk (P : Prep) (o : Obl) : Bool :=
  match o.2.1 with
  | some t => leafOk P o.1 t o.2.2
  | none => noneOk P o.1 o.2.2

/-- What a leaf asks to check: each claim, with the multipliers given for it; or, for at least one
claim of `any`, that not all of them are broken. -/
def leafObls (P : Prep) (B : Bounds) (ess : List (List Entry)) : List Obl :=
  if P.any.isEmpty then (List.range P.cl.size).map fun i => (B, some (target P i), ess.getD i [])
  else [(B, none, ess.getD 0 [])]

/-- What a tree asks to check: each leaf and each lemma, with its intervals and its form. -/
def obls (P : Prep) : Bounds → PTree → List Obl
  | B, .leaf es => leafObls P B [es]
  | B, .leaves ess => leafObls P B ess
  | B, .split k v t0 t1 =>
    obls P (narrow P B k (side B k true v)) t0 ++ obls P (narrow P B k (side B k false v)) t1
  | B, .lemma k up v es t =>
    (B, some (boundForm k up v), es) :: obls P (narrow P B k (side B k up v)) t

/-- **The check**: the network has a layer, and every leaf and lemma passes (on several cores). -/
def check (P : Prep) (t : PTree) : Bool :=
  decide (0 < P.nL) && Par.all (oblOk P) (obls P P.B0 t)

end Farkas

end NeuralNet

end Englib
