/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

/-!
# Fault trees: definitions

The definitions of `Englib.Core.Reliability.FaultTree` that the checker runs (see there for what
they mean), without its theorems, so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

mutual
/-- A fault tree over basic events numbered `0, 1, …`. -/
inductive FaultTree where
  /-- Basic event number `i`. -/
  | basic (i : Nat)
  /-- Both inputs happen. -/
  | and (a b : FaultTree)
  /-- At least one input happens. -/
  | or (a b : FaultTree)
  /-- At least `k` of the inputs happen. -/
  | vote (k : Nat) (ts : FaultTree.Inputs)

/-- The list of inputs of a vote gate. -/
inductive FaultTree.Inputs where
  /-- No input. -/
  | nil
  /-- One more input. -/
  | cons (t : FaultTree) (rest : FaultTree.Inputs)
end

instance : Inhabited FaultTree := ⟨.basic 0⟩

namespace FaultTree

mutual
/-- The basic events a tree uses. -/
def leaves : FaultTree → List Nat
  | basic i => [i]
  | and a b => leaves a ++ leaves b
  | or a b => leaves a ++ leaves b
  | vote _ ts => leavesL ts

/-- The basic events a list of inputs uses. -/
def leavesL : Inputs → List Nat
  | .nil => []
  | .cons t r => leaves t ++ leavesL r
end

/-- The two lists share no basic event. -/
def disjointL (l m : List Nat) : Bool := l.all fun i => !m.contains i

/-- Range for `P(A and B)` from ranges of `P(A)`, `P(B)`; `ind`: the product rule applies. -/
def andB (ind : Bool) (A B : Rat × Rat) : Rat × Rat :=
  if ind then (max 0 A.1 * max 0 B.1, min 1 A.2 * min 1 B.2)
  else (max 0 (A.1 + B.1 - 1), min A.2 B.2)

/-- Range for `P(A or B)` from ranges of `P(A)`, `P(B)`; `ind`: the product rule applies. -/
def orB (ind : Bool) (A B : Rat × Rat) : Rat × Rat :=
  if ind then (1 - (1 - max 0 A.1) * (1 - max 0 B.1), 1 - (1 - min 1 A.2) * (1 - min 1 B.2))
  else (max A.1 B.1, min 1 (A.2 + B.2))

/-- One step of a vote gate: range for `P((T and X) or (not T and Y))` from ranges of `P(T)`,
`P(X)`, `P(Y)`, where `X` and `Y` are made from other inputs; `ind`: `T` is independent of
them. -/
def voteStep (ind : Bool) (T X Y : Rat × Rat) : Rat × Rat :=
  if ind then
    let p := max 0 T.1
    let q := min 1 T.2
    (min (p * X.1 + (1 - p) * Y.1) (q * X.1 + (1 - q) * Y.1),
      max (p * X.2 + (1 - p) * Y.2) (q * X.2 + (1 - q) * Y.2))
  else (max 0 (T.1 + X.1 - 1) + max 0 (Y.1 - T.2), min T.2 X.2 + min (1 - T.1) Y.2)

mutual
/-- The computed range of the probability. `p i` is the range of basic event `i`. With
`indep = true`, gates whose inputs share no basic event use the product rule. -/
def bounds (indep : Bool) (p : Nat → Rat × Rat) : FaultTree → Rat × Rat
  | basic i => p i
  | and a b => andB (indep && disjointL (leaves a) (leaves b)) (bounds indep p a)
      (bounds indep p b)
  | or a b => orB (indep && disjointL (leaves a) (leaves b)) (bounds indep p a)
      (bounds indep p b)
  | vote k ts => voteB indep p k ts

/-- The computed range of "at least `k` of the inputs happen". -/
def voteB (indep : Bool) (p : Nat → Rat × Rat) : Nat → Inputs → Rat × Rat
  | 0, _ => (1, 1)
  | _ + 1, .nil => (0, 0)
  | k + 1, .cons t r => voteStep (indep && disjointL (leaves t) (leavesL r)) (bounds indep p t)
      (voteB indep p k r) (voteB indep p (k + 1) r)
end

end FaultTree

end Englib
