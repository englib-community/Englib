/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Graph

/-!
# The shape of an electrical network: fed, protected, no loops: definitions

The definitions of `Englib.Electrical.Power.CircuitTopology` (see there for what they mean), without
its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400805`
-/

@[expose] public section
universe u

namespace Englib

namespace Topo

/-- An electrical network: `n` nodes. `src k`: node `k` is a source (a supply, a transformer, a
generator). Every other node is fed by one cable from node `par k`. `dev k`: node `k` is a
protective device. `isLoad k`: node `k` is a load, drawing at most `L k` amperes (design
current). `rating k`: the rating of the cable that feeds node `k` (A). `devRating k`: the rated
current of device `k` (A). -/
structure Net where
  /-- Number of nodes. -/
  n : Nat
  /-- The node that feeds node `k` (for a node that is not a source). -/
  par : Nat → Nat
  /-- Node `k` is a source. -/
  src : Nat → Bool
  /-- Node `k` is a protective device. -/
  dev : Nat → Bool
  /-- Node `k` is a load. -/
  isLoad : Nat → Bool
  /-- The design current drawn at node `k` (A; 0 if it draws none). -/
  L : Nat → Rat
  /-- The current rating of the cable that feeds node `k` (A). -/
  rating : Nat → Rat
  /-- The rated current of device `k` (A). -/
  devRating : Nat → Rat

namespace Net

variable (N : Net)

/-- **The shape check**: every node that is not a source is fed from a node numbered before it,
and node 0 is a source. Then the cables form a forest: no loop. -/
def radialOk : Bool :=
  (List.range N.n).all fun k => N.src k || decide (N.par k < k)

variable {N}

variable (N)

/-- The nearest protective device upstream of node `k`: follow the cables towards the source
(at most `f` steps) and stop at the first device; `none` if a source comes first. -/
def guardAux : Nat → Nat → Option Nat
  | 0, _ => none
  | f + 1, k => if N.src k then none else if N.dev (N.par k) then some (N.par k)
      else guardAux f (N.par k)

/-- The nearest protective device upstream of the cable that feeds node `k` (`none` if there is
none between it and the source). -/
def guard (k : Nat) : Option Nat := N.guardAux N.n k

variable {N}

variable (N)

/-- One step of `flowArray`: node `c`'s total (in `acc`) is added to the node that feeds it, when
`c` is not a source and is fed from a node numbered before it. -/
def flowStep (c : Nat) (acc : Array Rat) : Array Rat :=
  if N.src c = false ∧ N.par c < c then acc.modify (N.par c) (· + acc[c]?.getD 0) else acc

/-- `flowStep` for the nodes `i - 1`, …, `1`, `0`, in that order. -/
def flowPass : Nat → Array Rat → Array Rat
  | 0, acc => acc
  | i + 1, acc => flowPass i (N.flowStep i acc)

/-- The flow of every node (the model's `flow`, `flowArray_spec`), in one backward pass from the
last node to the first: each node's design current plus the totals of the nodes it feeds. -/
def flowArray : Array Rat := N.flowPass N.n (Array.ofFn fun (k : Fin N.n) => N.L k)

/-- The rating checks of `ratingOk`, with `fl k` the current of the cable that feeds node `k`. -/
def ratingOkWith (fl : Nat → Rat) : Bool :=
  (List.range N.n).all fun k =>
    N.src k || (decide (fl k ≤ N.rating k) &&
      (!N.dev k || decide (fl k ≤ N.devRating k)) &&
      match N.guard k with
      | some d => decide (N.devRating d ≤ N.rating k)
      | none => true)

/-- The rating checks, the flows computed once by `flowArray`. Over `Rat`, the model's
`ratingOk` (`ratingOkQ_eq`); written by hand. -/
def ratingOkQ : Bool :=
  let f := N.flowArray
  N.ratingOkWith fun k => f[k]?.getD 0

variable {N}

/-- The cables as a graph on the nodes, keeping only those whose two ends pass `keep`. -/
def graph (N : Net) (keep : Nat → Bool) : FinGraph N.n :=
  ⟨(List.finRange N.n).filterMap fun (k : Fin N.n) =>
    if N.src k.1 = false ∧ keep k.1 = true ∧ keep (N.par k.1) = true then
      if h : N.par k.1 < N.n then Edge.mk? ⟨N.par k.1, h⟩ k else none
    else none⟩

/-- The network without its protective devices (every cable that touches one is cut). -/
def cut (N : Net) : FinGraph N.n := N.graph fun k => !N.dev k

/-- **The graph checks**: every load is reached from some source; and once the protective
devices are taken out, no load is reached from any source. -/
def graphOk (N : Net) : Bool :=
  (List.finRange N.n).all fun l => !N.isLoad l ||
    ((List.finRange N.n).any fun s => N.src s && (N.graph fun _ => true).reachClosure s l) &&
    ((List.finRange N.n).all fun s => !N.src s || !N.cut.reachClosure s l)

end Net

end Topo

end Englib

