/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Integer ranges: definitions

The definitions of `Englib.Core.IntRange` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace IntRange

/-- An operation on integers, as code computes it. Its arguments are earlier nodes (by number);
the constants of `div`, `rem`, `shl`, `shr` and `clamp` are part of the operation. -/
inductive Op where
  /-- The constant `k`. -/
  | const (k : Int)
  /-- The variable `x`. -/
  | var (x : Nat)
  /-- `a + b`. -/
  | add (a b : Nat)
  /-- `a - b`. -/
  | sub (a b : Nat)
  /-- `a · b`. -/
  | mul (a b : Nat)
  /-- `-a`. -/
  | neg (a : Nat)
  /-- The least of `a` and `b`. -/
  | min (a b : Nat)
  /-- The greatest of `a` and `b`. -/
  | max (a b : Nat)
  /-- `|a|`. -/
  | abs (a : Nat)
  /-- `a / k`, rounded toward zero (`/` of C, Rust, Java and Verilog on signed integers). -/
  | div (a : Nat) (k : Int)
  /-- The remainder of `div` (`%` of C, Rust and Java): `a - k · (a / k)`, of the sign of `a`. -/
  | rem (a : Nat) (k : Int)
  /-- `a · 2ᵏ` (a shift left, when it does not overflow). -/
  | shl (a : Nat) (k : Nat)
  /-- `a / 2ᵏ` rounded down (an arithmetic shift right). -/
  | shr (a : Nat) (k : Nat)
  /-- `a` saturated to `[lo, hi]`: `max lo (min a hi)`. -/
  | clamp (a : Nat) (lo hi : Int)
  deriving Inhabited

/-- The value of an operation, given the values `v` of the variables and `acc` of the earlier
nodes (a node out of reach counts as 0). -/
def Op.eval (v : Nat → Int) (acc : Array Int) : Op → Int
  | .const k => k
  | .var x => v x
  | .add a b => acc.getD a 0 + acc.getD b 0
  | .sub a b => acc.getD a 0 - acc.getD b 0
  | .mul a b => acc.getD a 0 * acc.getD b 0
  | .neg a => -acc.getD a 0
  | .min a b => Min.min (acc.getD a 0) (acc.getD b 0)
  | .max a b => Max.max (acc.getD a 0) (acc.getD b 0)
  | .abs a => if 0 ≤ acc.getD a 0 then acc.getD a 0 else -acc.getD a 0
  | .div a k => (acc.getD a 0).tdiv k
  | .rem a k => (acc.getD a 0).tmod k
  | .shl a k => acc.getD a 0 * 2 ^ k
  | .shr a k => acc.getD a 0 / 2 ^ k
  | .clamp a lo hi => Max.max lo (Min.min (acc.getD a 0) hi)

/-- The least and greatest of four integers. -/
def hull4 (p q r s : Int) : Int × Int :=
  (Min.min (Min.min p q) (Min.min r s), Max.max (Max.max p q) (Max.max r s))

/-- An interval containing the value of an operation, given intervals `b` of the variables and
`acc` of the earlier nodes. `div` and `rem` need `k > 0`, and `var` a known variable
(`Op.ok`). -/
def Op.ival (b : Nat → Int × Int) (acc : Array (Int × Int)) : Op → Int × Int
  | .const k => (k, k)
  | .var x => b x
  | .add a b => ((acc.getD a (0, 0)).1 + (acc.getD b (0, 0)).1,
      (acc.getD a (0, 0)).2 + (acc.getD b (0, 0)).2)
  | .sub a b => ((acc.getD a (0, 0)).1 - (acc.getD b (0, 0)).2,
      (acc.getD a (0, 0)).2 - (acc.getD b (0, 0)).1)
  | .mul a b =>
    let p := acc.getD a (0, 0)
    let q := acc.getD b (0, 0)
    hull4 (p.1 * q.1) (p.1 * q.2) (p.2 * q.1) (p.2 * q.2)
  | .neg a => (-(acc.getD a (0, 0)).2, -(acc.getD a (0, 0)).1)
  | .min a b => (Min.min (acc.getD a (0, 0)).1 (acc.getD b (0, 0)).1,
      Min.min (acc.getD a (0, 0)).2 (acc.getD b (0, 0)).2)
  | .max a b => (Max.max (acc.getD a (0, 0)).1 (acc.getD b (0, 0)).1,
      Max.max (acc.getD a (0, 0)).2 (acc.getD b (0, 0)).2)
  | .abs a =>
    let p := acc.getD a (0, 0)
    if 0 ≤ p.1 then p else if p.2 ≤ 0 then (-p.2, -p.1) else (0, Max.max (-p.1) p.2)
  | .div a k => ((acc.getD a (0, 0)).1.tdiv k, (acc.getD a (0, 0)).2.tdiv k)
  | .rem a k =>
    let p := acc.getD a (0, 0)
    if p.1.tdiv k = p.2.tdiv k then (p.1.tmod k, p.2.tmod k) else
    (if 0 ≤ p.1 then 0 else Max.max p.1 (1 - k), if p.2 ≤ 0 then 0 else Min.min p.2 (k - 1))
  | .shl a k => ((acc.getD a (0, 0)).1 * 2 ^ k, (acc.getD a (0, 0)).2 * 2 ^ k)
  | .shr a k => ((acc.getD a (0, 0)).1 / 2 ^ k, (acc.getD a (0, 0)).2 / 2 ^ k)
  | .clamp a lo hi => (Max.max lo (Min.min (acc.getD a (0, 0)).1 hi),
      Max.max lo (Min.min (acc.getD a (0, 0)).2 hi))

/-- The operation reads a variable among the `nV` given, and the constants of `div` and `rem` are
positive. -/
def Op.ok (nV : Nat) : Op → Bool
  | .var x => decide (x < nV)
  | .div _ k | .rem _ k => decide (0 < k)
  | _ => true

/-- A program: variables with ranges (inputs, and state variables whose range is an invariant),
nodes (operations on earlier nodes), the range declared for some nodes (their type, or a range
claimed), and for each state variable the node that gives its next value. -/
structure Program where
  /-- The range of each variable. -/
  range : Array (Int × Int)
  /-- The nodes. -/
  ops : Array Op
  /-- The range declared for each node, if any. -/
  bound : Array (Option (Int × Int))
  /-- The state variables, each with the node that gives its next value. -/
  next : Array (Nat × Nat)

namespace Program

variable (P : Program)

/-- The number of variables. -/
def nV : Nat := P.range.size

/-- The values of the nodes, given the values of the variables. -/
def values (v : Nat → Int) : Array Int :=
  P.ops.foldl (fun acc o => acc.push (o.eval v acc)) #[]

/-- Intervals containing the values of the nodes, given intervals of the variables. -/
def intervals (b : Nat → Int × Int) : Array (Int × Int) :=
  P.ops.foldl (fun acc o => acc.push (o.ival b acc)) #[]

/-- The ranges as a cell. -/
def rangeCell (x : Nat) : Int × Int := P.range.getD x (0, 0)

/-- The values `v` lie in the cell `b` (for every variable). -/
def inCell (b : Nat → Int × Int) (v : Nat → Int) : Prop :=
  ∀ x < P.nV, (b x).1 ≤ v x ∧ v x ≤ (b x).2

/-- Interval `p` lies inside interval `q`. -/
def sub (p q : Int × Int) : Bool := decide (q.1 ≤ p.1) && decide (p.2 ≤ q.2)

/-- On the cell `b`, every node with a declared range stays in it, and every next value of a
state variable stays in that variable's range: checked on the intervals. -/
def leafOk (b : Nat → Int × Int) : Bool :=
  let iv := P.intervals b
  (List.range P.ops.size).all (fun i => match P.bound.getD i none with
    | some q => sub (iv.getD i (0, 0)) q
    | none => true) &&
  P.next.all fun (x, i) => sub (iv.getD i (0, 0)) (P.rangeCell x)

/-- A tree of splits of the cell of values: a leaf, or a split of variable `x` at `c` into the
values `≤ c` and `> c`. -/
inductive Split where
  /-- Check the cell as it is. -/
  | leaf
  /-- Split variable `x` at `c`. -/
  | split (x : Nat) (c : Int) (le gt : Split)
  deriving Inhabited

/-- The cell `b` with variable `x` given the interval `q`. -/
def setCell (b : Nat → Int × Int) (x : Nat) (q : Int × Int) : Nat → Int × Int :=
  fun y => if y = x then q else b y

/-- Every leaf of the tree passes `leafOk` on its piece of the cell `b`. -/
def splitOk (b : Nat → Int × Int) : Split → Bool
  | .leaf => P.leafOk b
  | .split x c le gt => decide (x < P.nV) &&
      splitOk (setCell b x ((b x).1, Min.min c (b x).2)) le &&
      splitOk (setCell b x (Max.max (c + 1) (b x).1, (b x).2)) gt

/-- The check: the operations are well formed and the tree passes on the ranges. -/
def check (t : Split) : Bool := P.ops.all (Op.ok P.nV) && P.splitOk P.rangeCell t

end Program

/-- A table of cases over integer variables: the domain (a range per variable) and the cases,
each a box (an interval per variable, ends included; all must hold). -/
structure Table where
  /-- The range of each variable. -/
  range : Array (Int × Int)
  /-- The box of each case. -/
  cases : Array (Array (Int × Int))

namespace Table

variable (T : Table)

/-- The number of variables. -/
def nV : Nat := T.range.size

/-- The box of case `k`. -/
def box (k : Nat) (x : Nat) : Int × Int := (T.cases.getD k #[]).getD x (0, 0)

/-- The box of case `k` meets the cell `b`. -/
def meets (b : Nat → Int × Int) (k : Nat) : Bool :=
  (List.range T.nV).all fun x =>
    decide (Max.max (T.box k x).1 (b x).1 ≤ Min.min (T.box k x).2 (b x).2)

/-- The cell `b` lies inside the box of case `k`. -/
def contains (b : Nat → Int × Int) (k : Nat) : Bool :=
  (List.range T.nV).all fun x =>
    decide ((T.box k x).1 ≤ (b x).1) && decide ((b x).2 ≤ (T.box k x).2)

/-- On the cell `b`, among the candidate cases `cand`, keep those meeting it; a leaf must keep
exactly one, which contains the cell. -/
def splitOk (b : Nat → Int × Int) (cand : List Nat) : Program.Split → Bool
  | .leaf => match cand.filter (T.meets b) with
    | [k] => T.contains b k
    | _ => false
  | .split x c le gt =>
    let cand' := cand.filter (T.meets b)
    decide (x < T.nV) &&
      splitOk (Program.setCell b x ((b x).1, Min.min c (b x).2)) cand' le &&
      splitOk (Program.setCell b x (Max.max (c + 1) (b x).1, (b x).2)) cand' gt

/-- The ranges as a cell. -/
def rangeCell (x : Nat) : Int × Int := T.range.getD x (0, 0)

/-- The check: the tree passes on the domain, all cases candidates at the root. -/
def check (t : Program.Split) : Bool := T.splitOk T.rangeCell (List.range T.cases.size) t

end Table

end IntRange

end Englib
