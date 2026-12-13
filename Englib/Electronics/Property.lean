/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Electronics.SeqEquivalence

/-!
# Properties of circuits with flip-flops: always true after reset, and reachable events

Hardware designs carry *assertions*: signals that must be 1 at every clock step (a value stays
in its range, a rule of the design holds, two outputs are never on together). This file proves
them from a SAT proof that anyone can check again: a property net is always 1 after reset when
the circuit, with the property nets as its outputs, gives the same outputs as a circuit whose
outputs are always 1. That claim is the equivalence after reset of
`Englib.Electronics.SeqEquivalence`, proved by k-induction (with an invariant when needed).

It also checks *covers*: a given input sequence, from reset, makes a net 1 at its last step.
That shows that an event can happen (a transition is not dead code).

## Main definitions

* `Netlist.ones`: the circuit whose outputs are always 1.
* `Netlist.propOk`: the check of the properties. `Netlist.coverOk`: the check of a cover.

## Main statements

* `Netlist.prop_holds`: **every property net is 1 at every clock step after reset**, for every
  input sequence.
* `Netlist.cover_reached`: **the cover's input sequence gives a run from reset in which the
  net is 1 at the last step**.

## Limits

The netlist is the design as given (gates and flip-flops, one clock, a reset state). Timing,
power and what the netlist was made from are not checked.

## Tags

hardware verification, assertion, k-induction, cover, LRAT

## Summary

- Contents: assertions and covers of circuits with flip-flops
- Results: **every property signal is 1 at every clock step after reset, for every input sequence**,
  by k-induction with checked SAT proofs; covers: an input sequence that makes an event happen

## Field

ANZSRC 2020 `400902`
-/

@[expose] public section

namespace Englib

namespace Netlist

/-- The circuit with `nIn` inputs, no flip-flop, and `m` outputs that are all one gate giving
1. -/
def ones (nIn m : ℕ) : Circuit := ⟨nIn, 0, [(.one, [])], [], List.replicate m nIn⟩

/-- **The check of the properties**: the netlist with the nets `props` as its outputs gives the
same outputs as `ones` after reset (k-induction of depth `k`, invariant `inv`, base and step
proofs `pb` and `ps`). -/
def propOk (C : Circuit) (props : List ℕ) (k : ℕ) (reset : List Bool) (inv : List InvClause)
    (pb ps : Array Std.Tactic.BVDecide.LRAT.IntAction) : Bool :=
  seqOk { C with outs := props } (ones C.nIn props.length) k (reset, []) inv pb ps

/-- `ones` has a run for every input sequence: the inputs, and 1 on its gate. -/
theorem ones_steps (nIn m : ℕ) (x : ℕ → ℕ → Bool) :
    (ones nIn m).Steps x (fun t i => if i < nIn then x t i else true) := by
  intro t
  refine ⟨⟨fun i hi => by simp only [ones] at hi; simp [hi], fun j hj => by simp [ones] at hj, ?_⟩,
    fun j hj => by simp [ones] at hj⟩
  intro k hk
  simp only [ones, List.length_singleton, Nat.lt_one_iff] at hk
  subst hk
  simp [ones, Circuit.base, Op.eval]

/-- **Every property net is 1 at every clock step after reset**: for every input sequence and
every run of the netlist started in the reset state. -/
theorem prop_holds {C : Circuit} {props : List ℕ} {k : ℕ} {reset : List Bool}
    {inv : List InvClause} {pb ps : Array Std.Tactic.BVDecide.LRAT.IntAction}
    (h : propOk C props k reset inv pb ps = true) {x w : ℕ → ℕ → Bool} (hw : C.Steps x w)
    (h0 : ∀ j < C.nFF, w 0 (C.nIn + j) = reset.getD j false) :
    ∀ t, ∀ p ∈ props, w t p = true := by
  intro t p hp
  have hw' : ({ C with outs := props } : Circuit).Steps x w := hw
  have := (seq_equivalent h hw' (ones_steps C.nIn props.length x) h0
    (fun j hj => by simp [ones] at hj) t).1
  have hm : w t p ∈ props.map (w t) := List.mem_map_of_mem hp
  rw [show props.map (w t) = ({ C with outs := props } : Circuit).outs.map (w t) from rfl,
    this] at hm
  simp only [ones, List.map_replicate] at hm
  exact (List.eq_of_mem_replicate hm).trans (by simp)

/-! ### Covers: an event can happen -/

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
def coverOk (C : Circuit) (reset : List Bool) (xs : List (List Bool)) (c : ℕ) : Bool :=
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

/-- A trace that passes `traceOk` is a run. -/
theorem trace_run (C : Circuit) :
    ∀ (st : List Bool) (xs : List (List Bool)), traceOk C st xs = true →
      Run C st xs (trace C st xs)
  | _, [], _ => trivial
  | st, x :: xs, h => by
    simp only [traceOk, Bool.and_eq_true] at h
    exact ⟨Circuit.consistent_of h.1, trace_run C _ xs h.2⟩

/-- **The cover is reached**: the input sequence `xs` gives a run from `reset` in which the net
`c` is 1 at the last step. -/
theorem cover_reached {C : Circuit} {reset : List Bool} {xs : List (List Bool)} {c : ℕ}
    (h : coverOk C reset xs c = true) :
    Run C reset xs (trace C reset xs) ∧
      ∃ a, (trace C reset xs).getLast? = some a ∧ a.getD c false = true := by
  simp only [coverOk, Bool.and_eq_true] at h
  refine ⟨trace_run C reset xs h.1, ?_⟩
  revert h
  cases (trace C reset xs).getLast? with
  | none => simp
  | some a => intro h; exact ⟨a, rfl, h.2⟩

end Netlist

end Englib
