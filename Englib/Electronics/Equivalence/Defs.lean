/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Electronics.Netlist.Defs
public import Std.Tactic.BVDecide.LRAT.Checker

/-!
# Two netlists do the same, for every input: a SAT proof, checked: definitions

The definitions of `Englib.Electronics.Equivalence` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400902`
-/

@[expose] public section

open Std.Sat

namespace Englib

namespace Netlist

/-- A formula from lists of literals (`(v, true)`: variable `v`; `(v, false)`: its negation). -/
def toCNF (l : List (List (Nat × Bool))) : CNF Nat := ⟨(l.map CNF.Clause.ofLiterals).toArray⟩

/-- The clauses that say variable `y` is `op` of the variables `xs`, one per row of the gate's
table: for each combination `a` of the inputs, "the inputs are not `a`, or `y` is `op a`".
`2^k` clauses for `k` inputs. -/
def tableClauses (op : Op) (xs : List Nat) (y : Nat) : List (List (Nat × Bool)) :=
  (Circuit.allBits xs.length).map fun a =>
    (xs.zip a).map (fun p => (p.1, !p.2)) ++ [(y, op.eval a)]

/-- The clauses that say `y = p` exactly when every `x` in `xs` is 1 (an AND gate for
`p = true`, a NAND gate for `p = false`): "some `x` is 0, or `y = p`", and for each `x`,
"`y ≠ p`, or `x` is 1". `k + 1` clauses for `k` inputs. -/
def andClauses (xs : List Nat) (y : Nat) (p : Bool) : List (List (Nat × Bool)) :=
  (xs.map (·, false) ++ [(y, p)]) :: xs.map fun x => [(y, !p), (x, true)]

/-- The clauses that say `y = p` exactly when some `x` in `xs` is 1 (an OR gate for
`p = true`, a NOR gate for `p = false`): "`y ≠ p`, or some `x` is 1", and for each `x`,
"`x` is 0, or `y = p`". `k + 1` clauses for `k` inputs. -/
def orClauses (xs : List Nat) (y : Nat) (p : Bool) : List (List (Nat × Bool)) :=
  ((y, !p) :: xs.map (·, true)) :: xs.map fun x => [(x, false), (y, p)]

/-- The clauses that say variable `y` is `op` of the variables `xs`. AND, NAND, OR and NOR
gates take `k + 1` clauses for `k` inputs; the other gates one clause per row of their
table. -/
def gateClauses (op : Op) (xs : List Nat) (y : Nat) : List (List (Nat × Bool)) :=
  match op with
  | .and => andClauses xs y true
  | .nand => andClauses xs y false
  | .or => orClauses xs y true
  | .nor => orClauses xs y false
  | op => tableClauses op xs y

/-- An assignment satisfies a list of clauses. -/
def satB (σ : Nat → Bool) (l : List (List (Nat × Bool))) : Bool :=
  l.all fun c => c.any fun p => σ p.1 == p.2

/-- Every variable of the clauses is below `m`. -/
def Below (m : Nat) (l : List (List (Nat × Bool))) : Prop := ∀ c ∈ l, ∀ p ∈ c, p.1 < m

/-- A chain of 2-input XOR gates that computes `y` as `op` (XOR or XNOR) of `acc` and `rest`:
`f, f + 1, …` hold the XOR of `acc` and the first one, two, … of `rest`; the last step gives
`y`. It uses `rest.length - 1` helper variables, from `f`. -/
def chain (op : Op) (y : Nat) : Nat → List Nat → Nat → List (List (Nat × Bool))
  | acc, [], _ => tableClauses op [acc] y
  | acc, [x], _ => tableClauses op [acc, x] y
  | acc, x :: x' :: r, f => tableClauses .xor [acc, x] f ++ chain op y f (x' :: r) (f + 1)

/-- The number of helper variables a gate takes: `k - 2` for an XOR or XNOR gate with `k`
inputs, none for the others. -/
def auxN : Op → List Nat → Nat
  | .xor, xs => xs.length - 2
  | .xnor, xs => xs.length - 2
  | _, _ => 0

/-- The clauses of a gate, with helper variables from `f`: XOR and XNOR gates with three
inputs or more become chains (about `4 k` clauses instead of `2^k`); the others as in
`gateClauses`. -/
def gateEnc (op : Op) (xs : List Nat) (y f : Nat) : List (List (Nat × Bool)) :=
  match op, xs with
  | .xor, x :: x' :: x'' :: r => chain .xor y x (x' :: x'' :: r) f
  | .xnor, x :: x' :: x'' :: r => chain .xnor y x (x' :: x'' :: r) f
  | op, xs => gateClauses op xs y

/-- The clauses of a list of gates `(op, inputs, output)`, with helper variables from `f` on,
each gate after the previous one's. -/
def encGates : List (Op × List Nat × Nat) → Nat → List (List (Nat × Bool))
  | [], _ => []
  | (op, xs, y) :: r, f => gateEnc op xs y f ++ encGates r (f + auxN op xs)

variable (L R : Circuit)

/-- The variable of net `i` of `R`: the inputs and the state are shared with `L`; the gates of
`R` come after all the nets of `L`. -/
def rvar (i : Nat) : Nat := if i < R.base then i else L.size + (i - R.base)

/-- The pairs of nets to compare: outputs, then flip-flop inputs (the next state). -/
def pairs : List (Nat × Nat) := (L.outs ++ L.ffD).zip (R.outs ++ R.ffD)

/-- The first variable after the nets of both netlists: the "differ" variables start here. -/
def top : Nat := L.size + R.gates.length

/-- The first helper variable (for wide XOR gates): after the "differ" variables. -/
def auxBase : Nat := top L R + (pairs L R).length

/-- The gates of a netlist as `(op, input variables, output variable)`, with the variable of
each net given by `var`. -/
def trips (C : Circuit) (var : Nat → Nat) : List (Op × List Nat × Nat) :=
  C.gates.zipIdx.map fun e => (e.1.1, e.1.2.map var, var (C.base + e.2))

/-- The miter: both netlists' gates (helper variables from `auxBase`); for each pair `k`, a
variable `top + k` that is the XOR of the two nets; and a clause saying that one of these
variables is true (some output differs). -/
def miter : CNF Nat :=
  toCNF (encGates (trips L id ++ trips R (rvar L R)) (auxBase L R) ++
    ((pairs L R).zipIdx.flatMap fun e =>
      tableClauses .xor [e.1.1, rvar L R e.1.2] (top L R + e.2)) ++
    [(List.range (pairs L R).length).map fun k => (top L R + k, true)])

/-- The check: both netlists are well formed and alike in shape, and `proof` is an LRAT proof
that the miter has no solution. -/
def equivOk (proof : Array Std.Tactic.BVDecide.LRAT.IntAction) : Bool :=
  L.orderedB && R.orderedB && L.nIn == R.nIn && L.nFF == R.nFF &&
    (L.outs.length == R.outs.length) && Std.Tactic.BVDecide.LRAT.check proof (miter L R)

variable {L R}

/-- Net values of the two netlists as one assignment of the miter's variables. -/
def assign (wL wR : Nat → Bool) (v : Nat) : Bool :=
  if v < L.size then wL v
  else if v < top L R then wR (R.base + (v - L.size))
  else
    let p := (pairs L R).getD (v - top L R) (0, 0)
    xor (wL p.1) (wR p.2)

end Netlist

end Englib
