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

/-- Intervals for the outputs of the affine map of each layer (interval propagation). -/
def preB (Q : Query) : List (List Rat × List Rat) :=
  (Q.net.zip (insB Q.net Q.lo Q.hi)).map fun p => (affLo p.1 p.2.1 p.2.2, affHi p.1 p.2.1 p.2.2)

/-- A query with its tables computed once, for quick look-ups. -/
structure Prep where
  /-- The query. -/
  Q : Query
  /-- Lower ends of the intervals of the affine outputs, per layer. -/
  pl : Array (Array Rat)
  /-- Upper ends, per layer. -/
  ph : Array (Array Rat)
  /-- The weight rows of each layer. -/
  rows : Array (Array (List Rat))
  /-- The biases of each layer. -/
  bias : Array (Array Rat)

/-- The tables of a query. -/
def prep (Q : Query) : Prep :=
  { Q := Q, pl := ((preB Q).map fun p => p.1.toArray).toArray,
    ph := ((preB Q).map fun p => p.2.toArray).toArray,
    rows := (Q.net.map fun L => L.W.toArray).toArray,
    bias := (Q.net.map fun L => L.b.toArray).toArray }

namespace Prep

variable (P : Prep)

/-- The number of layers. -/
def nL : Nat := P.Q.net.length

/-- Lower end of the interval of affine output `j` of layer `ℓ`. -/
def lb (ℓ j : Nat) : Rat := (P.pl.getD ℓ #[]).getD j 0

/-- Upper end of the interval of affine output `j` of layer `ℓ`. -/
def ub (ℓ j : Nat) : Rat := (P.ph.getD ℓ #[]).getD j 0

/-- Weight row `j` of layer `ℓ`. -/
def row (ℓ j : Nat) : List Rat := (P.rows.getD ℓ #[]).getD j []

/-- Bias `j` of layer `ℓ`. -/
def bi (ℓ j : Nat) : Rat := (P.bias.getD ℓ #[]).getD j 0

/-- The number of outputs of layer `ℓ` (rows that have a bias). -/
def nOut (ℓ : Nat) : Nat := min (P.rows.getD ℓ #[]).size (P.bias.getD ℓ #[]).size

end Prep

/-- The phase chosen for neuron `j` of layer `ℓ` on a path of case splits (the latest choice),
`true` for active (`z ≥ 0`), `false` for inactive (`z ≤ 0`). -/
def phaseOf (path : List (Nat × Nat × Bool)) (ℓ j : Nat) : Option Bool :=
  (path.find? fun e => e.1 == ℓ && e.2.1 == j).map (·.2.2)

/-- The interval of each variable on a path of case splits: interval propagation from the input
box, narrowed by the phases chosen on the path. Variables outside the network get `[0, 0]`. -/
def bnd (P : Prep) (path : List (Nat × Nat × Bool)) (k : Key) : Rat × Rat :=
  let m := k.1 / 2
  let j := k.2
  if k.1 % 2 = 0 then
    if m = 0 then (P.Q.lo.getD j 0, P.Q.hi.getD j 0)
    else if m < P.nL then
      match phaseOf path (m - 1) j with
      | some false => (0, 0)
      | _ => (max (P.lb (m - 1) j) 0, max (P.ub (m - 1) j) 0)
    else (0, 0)
  else if m < P.nL then
    match phaseOf path m j with
    | some true => (max (P.lb m j) 0, P.ub m j)
    | some false => (P.lb m j, min (P.ub m j) 0)
    | none => (P.lb m j, P.ub m j)
  else (0, 0)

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
def triForm (P : Prep) (ℓ j : Nat) : Form :=
  let s := P.ub ℓ j / (P.ub ℓ j - P.lb ℓ j)
  ⟨[((2 * ℓ + 1, j), s), ((2 * ℓ + 2, j), -1)], -(s * P.lb ℓ j)⟩

/-- The fact named by a multiplier `(kind, ℓ, j, m)`, if it may be used with this multiplier on
this path: kind 0, the affine map (any sign); 1, `a ≥ z` (`m ≥ 0`); 2, the triangle
(`m ≥ 0`, and `l < 0 < u`); 3, `a = z` (any sign; the neuron is active on the path, or `l ≥ 0`). -/
def entryForm (P : Prep) (path : List (Nat × Nat × Bool)) (e : Nat × Nat × Nat × Rat) :
    Option Form :=
  let kd := e.1
  let ℓ := e.2.1
  let j := e.2.2.1
  let m := e.2.2.2
  if kd = 0 then
    if ℓ < P.nL ∧ j < P.nOut ℓ then some (affForm P ℓ j) else none
  else if kd = 1 then
    if ℓ + 1 < P.nL ∧ 0 ≤ m then some (reluForm ℓ j) else none
  else if kd = 2 then
    if ℓ + 1 < P.nL ∧ 0 ≤ m ∧ P.lb ℓ j < 0 ∧ 0 < P.ub ℓ j then some (triForm P ℓ j) else none
  else if kd = 3 then
    if ℓ + 1 < P.nL ∧ (phaseOf path ℓ j = some true ∨ 0 ≤ P.lb ℓ j) then some (reluForm ℓ j)
    else none
  else none

/-- The claim as a form: `d − c · y`, where `y` is the output of the last layer. -/
def target (P : Prep) : Form := ⟨terms (2 * (P.nL - 1) + 1) 0 P.Q.c, P.Q.d⟩

/-- The rest `d − c · y − Σ m · fact` of a leaf, given the facts of its multipliers. -/
def rest (P : Prep) (fs : List (Rat × Form)) : Form :=
  ⟨(target P).coef ++ fs.flatMap (fun q => q.2.coef.map fun p => (p.1, -q.1 * p.2)),
    (target P).const - (fs.map fun q => q.1 * q.2.const).sum⟩

/-- A leaf: every multiplier names a fact that may be used on this path, and the rest is at least
0 over the intervals of the path. -/
def leafOk (P : Prep) (path : List (Nat × Nat × Bool)) (es : List (Nat × Nat × Nat × Rat)) :
    Bool :=
  match es.mapM (fun e => (entryForm P path e).map fun f => (e.2.2.2, f)) with
  | none => false
  | some fs => decide (0 ≤ (rest P fs).low (bnd P path))

/-- A proof tree: a leaf with its multipliers, or a case split on neuron `j` of layer `ℓ` with
the inactive and the active case. -/
inductive PTree where
  /-- A leaf: multipliers `(kind, ℓ, j, m)`. -/
  | leaf (es : List (Nat × Nat × Nat × Rat))
  /-- A case split on neuron `j` of layer `ℓ`: inactive (`z ≤ 0`), then active (`z ≥ 0`). -/
  | split (ℓ j : Nat) (off on : PTree)

/-- Every leaf with its path of case splits. -/
def leaves : List (Nat × Nat × Bool) → PTree → List (List (Nat × Nat × Bool) ×
    List (Nat × Nat × Nat × Rat))
  | path, .leaf es => [(path, es)]
  | path, .split ℓ j t0 t1 => leaves ((ℓ, j, false) :: path) t0 ++ leaves ((ℓ, j, true) :: path) t1

/-- **The check**: the network has a layer, every split is on a hidden neuron, and every leaf
passes (on several cores). -/
def check (P : Prep) (t : PTree) : Bool :=
  decide (0 < P.nL) &&
    Par.all (fun q => q.1.all (fun e => decide (e.1 + 1 < P.nL)) && leafOk P q.1 q.2)
      (leaves [] t)

end Farkas

end NeuralNet

end Englib
