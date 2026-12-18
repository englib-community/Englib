/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Electronics.Equivalence.Defs

/-!
# Two circuits with memory do the same after reset, by k-induction: definitions

The definitions of `Englib.Electronics.SeqEquivalence` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400902`
-/

@[expose] public section

open Std.Sat

namespace Englib

namespace Netlist

namespace Circuit

variable (C : Circuit)

/-- A run of the netlist: `w t i` is the value of net `i` at clock step `t`, for the inputs
`x t`. At each step every gate does its job, and the flip-flops at step `t + 1` hold what their
D nets had at step `t`. The state at step `0` is `w 0 (nIn + j)`. -/
def Steps (x w : Nat → Nat → Bool) : Prop :=
  ∀ t, C.Consistent (x t) (fun j => w t (C.nIn + j)) (w t) ∧
    ∀ j < C.nFF, w (t + 1) (C.nIn + j) = w t (C.ffD.getD j 0)

/-- The variable of net `i` at step `t`, when the netlist is copied once per step. Inputs:
`t * nIn + i`. The state at step `0`: `a + j`; at step `t + 1`: the variable of the D net at
step `t` (the same value, so the same variable). Gate `k`: `g + t * (number of gates) + k`. -/
def nv (a g : Nat) : Nat → Nat → Nat
  | 0, i => if i < C.nIn then 0 * C.nIn + i else if i < C.base then a + (i - C.nIn)
      else g + 0 * C.gates.length + (i - C.base)
  | t + 1, i => if i < C.nIn then (t + 1) * C.nIn + i
      else if i < C.base then nv a g t (C.ffD.getD (i - C.nIn) 0)
      else g + (t + 1) * C.gates.length + (i - C.base)

variable {C}

end Circuit

/-- The gates of `n` copies of a netlist, one per clock step, as `(op, input variables,
output variable)`. -/
def sideTrips (C : Circuit) (a g n : Nat) : List (Op × List Nat × Nat) :=
  (List.range n).flatMap fun t => C.gates.zipIdx.map fun e =>
    (e.1.1, e.1.2.map (C.nv a g t), C.nv a g t (C.base + e.2))

section Unroll

variable (L R : Circuit) (n : Nat)

/-- Where the step-0 state of `R` starts; the inputs come first (`n * nIn` variables), then
the step-0 state of `L`. -/
def aR : Nat := n * L.nIn + L.nFF

/-- Where the gates of `L` start. -/
def gL : Nat := aR L n + R.nFF

/-- Where the gates of `R` start. -/
def gR : Nat := gL L R n + n * L.gates.length

/-- The first variable after all the nets: the "differ" variables start here. -/
def utop : Nat := gR L R n + n * R.gates.length

/-- The variable of net `i` of `L` at step `t`. -/
def vL : Nat → Nat → Nat := L.nv (n * L.nIn) (gL L R n)

/-- The variable of net `i` of `R` at step `t`. -/
def vR : Nat → Nat → Nat := R.nv (aR L n) (gR L R n)

/-- The pairs of output variables at step `t`. -/
def outPairs (t : Nat) : List (Nat × Nat) :=
  (L.outs.zip R.outs).map fun p => (vL L R n t p.1, vR L R n t p.2)

/-- The pairs to show equal: the outputs at each step of `goal`. -/
def goalPairs (goal : List Nat) : List (Nat × Nat) := goal.flatMap (outPairs L R n)

/-- A clause of an invariant: literals `(side, net, value)`, where side `false` is `L` and
`true` is `R`. The clause holds when at least one of its nets has the value given. -/
abbrev InvClause := List (Bool × Nat × Bool)

/-- The variable of an invariant literal at step `t`. -/
def invVar (t : Nat) (l : Bool × Nat × Bool) : Nat :=
  if l.1 then vR L R n t l.2.1 else vL L R n t l.2.1

/-- An invariant clause at step `t`, on the variables. -/
def invLits (t : Nat) (c : InvClause) : List (Nat × Bool) :=
  c.map fun l => (invVar L R n t l, l.2.2)

/-- The invariant clauses to show at the steps of `goal`. -/
def brokenLits (inv : List InvClause) (goal : List Nat) : List (List (Nat × Bool)) :=
  goal.flatMap fun t => inv.map (invLits L R n t)

/-- The first "broken" variable (one per invariant clause to show): after the "differ"
variables. -/
def bbase (goal : List Nat) : Nat := utop L R n + (goalPairs L R n goal).length

/-- The first helper variable (for wide XOR gates): after the "broken" variables. -/
def uaux (inv : List InvClause) (goal : List Nat) : Nat :=
  bbase L R n goal + (brokenLits L R n inv goal).length

/-- The clauses besides the gates, in this order:
* the reset states, if given;
* "the outputs agree" and "the invariant holds" at each step of `assume`;
* for each pair `q` of outputs to show equal, a variable `utop + q` that is their XOR;
* for each invariant clause `r` to show, a variable `bbase + r` that can be true only if the
  clause is false;
* one clause: "some output differs, or some invariant clause is false", at a step of
  `goal`. -/
def restClauses (reset : Option (List Bool × List Bool)) (inv : List InvClause)
    (assume goal : List Nat) : List (List (Nat × Bool)) :=
  let gp := goalPairs L R n goal
  let bl := brokenLits L R n inv goal
  ((reset.map fun r => (List.range L.nFF).map (fun j => [(n * L.nIn + j, r.1.getD j false)]) ++
      (List.range R.nFF).map fun j => [(aR L n + j, r.2.getD j false)]).getD []) ++
    (assume.flatMap fun t => (outPairs L R n t).flatMap fun p =>
      [[(p.1, false), (p.2, true)], [(p.1, true), (p.2, false)]]) ++
    (assume.flatMap fun t => inv.map (invLits L R n t)) ++
    (gp.zipIdx.flatMap fun e => tableClauses .xor [e.1.1, e.1.2] (utop L R n + e.2)) ++
    (bl.zipIdx.flatMap fun e => e.1.map fun q => [(bbase L R n goal + e.2, false), (q.1, !q.2)]) ++
    [(List.range gp.length).map (fun q => (utop L R n + q, true)) ++
      (List.range bl.length).map fun r => (bbase L R n goal + r, true)]

/-- The nets of the invariant exist. -/
def invOk (inv : List InvClause) : Bool :=
  inv.all fun c => c.all fun l => if l.1 then decide (l.2.1 < R.size) else decide (l.2.1 < L.size)

/-- The formula for `n` steps: both netlists copied `n` times with shared inputs (helper
variables from `uaux`), then `restClauses`. -/
def unrollCNF (reset : Option (List Bool × List Bool)) (inv : List InvClause)
    (assume goal : List Nat) : CNF Nat :=
  toCNF (encGates (sideTrips L (n * L.nIn) (gL L R n) n ++ sideTrips R (aR L n) (gR L R n) n)
    (uaux L R n inv goal) ++ restClauses L R n reset inv assume goal)

/-- The check: both netlists are well formed, with the same inputs and as many outputs; the
nets of the invariant exist; the steps named are among the `n`; and `proof` shows that
`unrollCNF` has no solution. -/
def unrollOk (reset : Option (List Bool × List Bool)) (inv : List InvClause)
    (assume goal : List Nat) (proof : Array Std.Tactic.BVDecide.LRAT.IntAction) : Bool :=
  L.orderedB && R.orderedB && L.nIn == R.nIn && L.outs.length == R.outs.length &&
    invOk L R inv && assume.all (· < n) && goal.all (· < n) &&
    Std.Tactic.BVDecide.LRAT.check proof (unrollCNF L R n reset inv assume goal)

end Unroll

/-- The values of two runs on the unrolled variables (below `utop`). -/
def dec (L R : Circuit) (n : Nat) (x wL wR : Nat → Nat → Bool) (v : Nat) : Bool :=
  if v < n * L.nIn then x (v / L.nIn) (v % L.nIn)
  else if v < aR L n then wL 0 (L.nIn + (v - n * L.nIn))
  else if v < gL L R n then wR 0 (R.nIn + (v - aR L n))
  else if v < gR L R n then
    wL ((v - gL L R n) / L.gates.length) (L.base + (v - gL L R n) % L.gates.length)
  else wR ((v - gR L R n) / R.gates.length) (R.base + (v - gR L R n) % R.gates.length)

/-- The invariant holds for the net values `wL`, `wR` at one clock step: every clause has a
net with the value given. -/
def InvHolds (inv : List InvClause) (wL wR : Nat → Bool) : Prop :=
  ∀ c ∈ inv, ∃ l ∈ c, (if l.1 then wR else wL) l.2.1 = l.2.2

/-- At one clock step: the outputs agree and the invariant holds. -/
def Agree (L R : Circuit) (inv : List InvClause) (wL wR : Nat → Bool) : Prop :=
  L.outs.map wL = R.outs.map wR ∧ InvHolds inv wL wR

/-- The two checks of k-induction, with an invariant `inv`: the base (`k` steps from the reset
states `reset`, proof `pb`) and the step (`k + 1` steps from any states, proof `ps`). With no
invariant (`[]`), plain k-induction. -/
def seqOk (L R : Circuit) (k : Nat) (reset : List Bool × List Bool) (inv : List InvClause)
    (pb ps : Array Std.Tactic.BVDecide.LRAT.IntAction) : Bool :=
  unrollOk L R k (some reset) inv [] (List.range k) pb &&
    unrollOk L R (k + 1) none inv (List.range k) [k] ps

end Netlist

end Englib
