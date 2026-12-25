/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.NeuralNet.Farkas.Defs

/-!
# VNN-LIB properties of a ReLU network: definitions

The definitions of `Englib.Core.NeuralNet.Vnnlib` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace NeuralNet

namespace Vnnlib

open Farkas (Key Form keyLe combine Query Extra AnyClaim PTree)

/-! ### A property as it is written -/

/-- A term of a property: a number, the input `X_i`, the output `Y_j`, or an operation. -/
inductive Term where
  /-- A number. -/
  | num (q : Rat)
  /-- The input `X_i`. -/
  | inp (i : Nat)
  /-- The output `Y_j`. -/
  | out (j : Nat)
  /-- A sum. -/
  | add (s t : Term)
  /-- An opposite. -/
  | neg (s : Term)
  /-- A product. -/
  | mul (s t : Term)
  /-- A quotient. -/
  | div (s t : Term)
  deriving Repr, Inhabited

/-- The value of a term for the input `x` and the output `y`. -/
def Term.eval (x y : List Rat) : Term → Rat
  | .num q => q
  | .inp i => x.getD i 0
  | .out j => y.getD j 0
  | .add s t => s.eval x y + t.eval x y
  | .neg s => -s.eval x y
  | .mul s t => s.eval x y * t.eval x y
  | .div s t => s.eval x y / t.eval x y

/-- A formula of a property. -/
inductive Formula where
  /-- `true`. -/
  | tru
  /-- `false`. -/
  | fls
  /-- `s ≤ t`. -/
  | le (s t : Term)
  /-- `s < t`. -/
  | lt (s t : Term)
  /-- Both. -/
  | and (f g : Formula)
  /-- At least one. -/
  | or (f g : Formula)
  deriving Repr, Inhabited

/-- **What a formula says** of the input `x` and the output `y`. -/
def Formula.Holds (x y : List Rat) : Formula → Prop
  | .tru => True
  | .fls => False
  | .le s t => s.eval x y ≤ t.eval x y
  | .lt s t => s.eval x y < t.eval x y
  | .and f g => f.Holds x y ∧ g.Holds x y
  | .or f g => f.Holds x y ∨ g.Holds x y

/-- The conjunction of a list of formulas (the assertions of a file). -/
def conj (fs : List Formula) : Formula := fs.foldr .and .tru

/-! ### Its atoms and its normal form -/

/-- The values of the variables: `(0, i)` is the input `X_i`, any other `(_, j)` the output
`Y_j`. -/
def env (x y : List Rat) (k : Key) : Rat := if k.1 = 0 then x.getD k.2 0 else y.getD k.2 0

/-- A form times a number. -/
def scale (a : Rat) (f : Form) : Form := ⟨f.coef.map fun p => (p.1, a * p.2), a * f.const⟩

/-- A form with one term per variable, in order, and none that is 0. -/
def norm (f : Form) : Form :=
  ⟨(combine (f.coef.mergeSort fun a b => keyLe a.1 b.1)).filter (·.2 != 0), f.const⟩

/-- A term as a linear form; `none` for a product of variables, or a division by a variable or
by 0. -/
def Term.lin : Term → Option Form
  | .num q => some ⟨[], q⟩
  | .inp i => some ⟨[((0, i), 1)], 0⟩
  | .out j => some ⟨[((1, j), 1)], 0⟩
  | .add s t => do
    let f ← s.lin
    let g ← t.lin
    return ⟨f.coef ++ g.coef, f.const + g.const⟩
  | .neg s => do return scale (-1) (← s.lin)
  | .mul s t => do
    let f ← s.lin
    let g ← t.lin
    if f.coef.isEmpty then return scale f.const g
    else if g.coef.isEmpty then return scale g.const f
    else none
  | .div s t => do
    let f ← s.lin
    let g ← t.lin
    if g.coef.isEmpty && g.const != 0 then return scale g.const⁻¹ f else none

/-- An atom: a form that is at least 0, or above 0 when `strict`. -/
structure Atom where
  /-- The form. -/
  f : Form
  /-- Whether 0 is excluded. -/
  strict : Bool

instance : Inhabited Atom := ⟨⟨⟨[], 0⟩, false⟩⟩

/-- The atom holds for the values `V`. -/
def Atom.Holds (a : Atom) (V : Key → Rat) : Prop :=
  if a.strict then 0 < a.f.eval V else 0 ≤ a.f.eval V

/-- The normal form of `s ≤ t` (`s < t` when `strict`): one atom, or nothing to require, or
nothing possible, when no variable is left. -/
def atomDnf (s t : Term) (strict : Bool) : Option (List (List Atom)) := do
  let f ← s.lin
  let g ← t.lin
  let h := norm ⟨g.coef ++ (scale (-1) f).coef, g.const - f.const⟩
  if h.coef.isEmpty then
    return if (if strict then decide (0 < h.const) else decide (0 ≤ h.const)) then [[]] else []
  else return [[⟨h, strict⟩]]

/-- **The disjunctive normal form**: lists of atoms; the formula holds only if every atom of one of
them does. `none` if a term is not linear. -/
def Formula.dnf : Formula → Option (List (List Atom))
  | .tru => some [[]]
  | .fls => some []
  | .le s t => atomDnf s t false
  | .lt s t => atomDnf s t true
  | .and f g => do
    let a ← f.dnf
    let b ← g.dnf
    return a.flatMap fun c => b.map (c ++ ·)
  | .or f g => do return (← f.dnf) ++ (← g.dnf)

/-- The number of disjuncts of the normal form, or more (computed before it is built, since
conjunctions multiply them). -/
def Formula.count : Formula → Nat
  | .and f g => f.count * g.count
  | .or f g => f.count + g.count
  | .fls => 0
  | _ => 1

/-! ### One disjunct as a query of `Farkas` -/

/-- The weights of the variables of numbers `i, i + 1, …, i + k − 1` in a list of terms sorted by
variable, and the terms that are left over (none, if the list is sorted and within range). -/
def fill : Nat → Nat → List (Key × Rat) → List Rat × List (Key × Rat)
  | 0, _, L => ([], L)
  | k + 1, i, [] => let r := fill k (i + 1) []; (0 :: r.1, r.2)
  | k + 1, i, p :: L =>
    if p.1.2 = i then let r := fill k (i + 1) L; (p.2 :: r.1, r.2)
    else let r := fill k (i + 1) (p :: L); (0 :: r.1, r.2)

/-- The row of `n` weights of a list of terms; `none` if a variable is out of range. -/
def dense (n : Nat) (L : List (Key × Rat)) : Option (List Rat) :=
  let r := fill n 0 L
  if r.2.isEmpty then some r.1 else none

/-- The bound that an atom on the input `X_i` alone gives: from below when `up` is false (a positive
weight), from above when it is true (a negative one). -/
def boundOf (up : Bool) (i : Nat) (a : Atom) : Option Rat :=
  match a.f.coef with
  | [(k, w)] =>
    if k = (0, i) ∧ (if up then w < 0 else 0 < w) then some (-a.f.const / w) else none
  | _ => none

/-- For each input, the position in `A` of the atom that bounds it best (`up`: from above). A
search only: `mkBox` reads the bounds from the atoms themselves. -/
def bestAt (up : Bool) (n : Nat) (A : Array Atom) : Array Nat := Id.run do
  let mut at_ : Array Nat := Array.replicate n A.size
  for j in [0:A.size] do
    match (A.getD j default).f.coef with
    | [((0, i), _)] =>
      if let some v := boundOf up i (A.getD j default) then
        match boundOf up i (A.getD (at_.getD i A.size) default) with
        | none => at_ := at_.setIfInBounds i j
        | some u => if (if up then v < u else u < v) then at_ := at_.setIfInBounds i j
    | _ => pure ()
  return at_

/-- One end of the box of a disjunct, from the atoms at the positions `ix`; `none` if an input has
no bound there. -/
def mkBox (up : Bool) (n : Nat) (A : Array Atom) (ix : Array Nat) : Option (List Rat) :=
  (List.range n).mapM fun i => boundOf up i (A.getD (ix.getD i A.size) default)

/-- Whether an atom is on inputs alone. -/
def Atom.onInputs (a : Atom) : Bool := a.f.coef.all fun p => p.1.1 == 0

/-- An atom on several inputs as a constraint `a · x ≤ b`. -/
def mkCon (n : Nat) (a : Atom) : Option (List Rat × Rat) := do
  return (← dense n (scale (-1) a.f).coef, a.f.const)

/-- An atom with outputs, negated: `a · x + c · y < −k` for the atom `0 ≤ a · x + c · y + k`
(`≤ −k` for a strict one). -/
def mkClaim (n m : Nat) (a : Atom) : Option AnyClaim := do
  let u ← dense n (a.f.coef.filter fun p => p.1.1 == 0)
  let v ← dense m (a.f.coef.filter fun p => !(p.1.1 == 0))
  return { a := u, c := v, d := -a.f.const, strict := !a.strict }

/-- **A disjunct as a query**: its box, the constraints on several inputs, and at least one of the
other atoms negated (`0 ≤ −1`, which is false, when there is none). `none` if an input has no lower
or no upper bound. -/
def mkCase (net : List Layer) (n m : Nat) (c : List Atom) : Option (Query × Extra) := do
  let A := c.toArray
  let lo ← mkBox false n A (bestAt false n A)
  let hi ← mkBox true n A (bestAt true n A)
  let cons ← (c.filter fun a => a.onInputs && a.f.coef.length != 1).mapM (mkCon n)
  let cls ← (c.filter fun a => !a.onInputs).mapM (mkClaim n m)
  return (⟨net, lo, hi, [], 0⟩,
    { A := cons.map (·.1), b := cons.map (·.2),
      any := if cls.isEmpty then [{ c := [], d := -1 }] else cls })

/-- Whether the box of a query is empty: a lower end above its upper end. -/
def emptyBox (Q : Query) : Bool := (Q.lo.zip Q.hi).any fun p => decide (p.2 < p.1)

/-- **The check of a disjunct**: no input gives it, since its box is empty, or by a proof tree that
at least one of its other atoms is false at each input of its input set. -/
def caseOk (net : List Layer) (n m : Nat) (c : List Atom) (t : Option PTree) : Bool :=
  match mkCase net n m c with
  | none => false
  | some (Q, X) => emptyBox Q || match t with
    | none => false
    | some t => Farkas.check (Farkas.prep Q X) t

/-- The box of a disjunct. -/
def boxOf (net : List Layer) (n m : Nat) (c : List Atom) : Option (List Rat × List Rat) :=
  (mkCase net n m c).map fun q => (q.1.lo, q.1.hi)

/-- `caseOk`, with the tables `P0` of the network and the box `b`, and the ranges `R` of its
neurons, computed once for the disjuncts that have this box. -/
def caseOkWith (net : List Layer) (n m : Nat) (b : List Rat × List Rat)
    (P0 : Thunk Farkas.Prep) (R : Thunk Farkas.Bounds) (c : List Atom) (t : Option PTree) : Bool :=
  match mkCase net n m c with
  | none => false
  | some (Q, X) => emptyBox Q || match t with
    | none => false
    | some t =>
      if Q.lo = b.1 ∧ Q.hi = b.2 then Farkas.checkFrom (P0.get.reuse Q X) R t
      else Farkas.check (Farkas.prep Q X) t

/-- **The check of a property**: a proof for each disjunct of the assertions, in order. -/
def unsatB (net : List Layer) (n m : Nat) (fs : List Formula) (ts : List (Option PTree)) : Bool :=
  match (conj fs).dnf with
  | none => false
  | some D =>
    let b := (D.head?.bind (boxOf net n m)).getD ([], [])
    let P0 := Thunk.mk fun _ => Farkas.basePrep net b.1 b.2
    let R := Thunk.mk fun _ => Farkas.ranges P0.get P0.get.B0
    D.length == ts.length && (D.zip ts).all fun p => caseOkWith net n m b P0 R p.1 p.2

end Vnnlib

end NeuralNet

end Englib
