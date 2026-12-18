/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Electronics.SeqEquivalence.Defs

/-!
# Properties of circuits with flip-flops: always true after reset, and reachable events: definitions

The definitions of `Englib.Electronics.Property` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400902`
-/

@[expose] public section

namespace Englib

namespace Netlist

/-- The circuit with `nIn` inputs, no flip-flop, and `m` outputs that are all one gate giving
1. -/
def ones (nIn m : Nat) : Circuit := ⟨nIn, 0, [(.one, [])], [], List.replicate m nIn⟩

/-- The net values at each step of a run from the state `st`, for the inputs `xs` (one list
per step), computed gate by gate. -/
def trace (C : Circuit) : List Bool → List (List Bool) → List (Array Bool)
  | _, [] => []
  | st, x :: xs =>
    let a := C.fill x st
    a :: trace C (C.ffD.map (a.getD · false)) xs

/-- Each step of a trace obeys the inputs, the state and every gate. -/
def traceOk (C : Circuit) : List Bool → List (List Bool) → Bool
  | _, [] => true
  | st, x :: xs =>
    let a := C.fill x st
    C.consistentB x st a && traceOk C (C.ffD.map (a.getD · false)) xs

/-- **The check of a cover**: the run from `reset` for the inputs `xs` obeys every gate at
every step, and the net `c` is 1 at the last step. -/
def coverOk (C : Circuit) (reset : List Bool) (xs : List (List Bool)) (c : Nat) : Bool :=
  traceOk C reset xs && match (trace C reset xs).getLast? with
    | some a => a.getD c false
    | none => false

/-- A finite run: each array of net values obeys its inputs, its state and every gate, and the
state of each step is what the flip-flops stored at the step before. -/
def Run (C : Circuit) : List Bool → List (List Bool) → List (Array Bool) → Prop
  | _, [], [] => True
  | st, x :: xs, a :: as =>
    C.Consistent (x.getD · false) (st.getD · false) (a.getD · false) ∧
      Run C (C.ffD.map (a.getD · false)) xs as
  | _, _, _ => False

/-- **The check of the properties**: the netlist with the nets `props` as its outputs gives the
same outputs as `ones` after reset (k-induction of depth `k`, invariant `inv`, base and step
proofs `pb` and `ps`). -/
def propOk (C : Circuit) (props : List Nat) (k : Nat) (reset : List Bool) (inv : List InvClause)
    (pb ps : Array Std.Tactic.BVDecide.LRAT.IntAction) : Bool :=
  seqOk { C with outs := props } (ones C.nIn props.length) k (reset, []) inv pb ps

end Netlist

end Englib
