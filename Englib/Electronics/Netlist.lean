/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Electronics.Netlist.Defs
public import Mathlib.Data.List.Basic
public import Mathlib.Order.Basic
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Tactic.Linarith

/-!
# Logic schematics: one driver per net, no loop without a flip-flop, the truth table holds

A logic schematic as a netlist: primary inputs, gates (AND, OR, NAND, NOR, XOR, XNOR, NOT,
buffer, multiplexer, constants) and D flip-flops, joined by nets. The checks an engineer makes
on the schematic:

* every net has **exactly one driver** (no floating input, no two outputs shorted together);
* **no combinational loop**: every loop passes through a flip-flop. Then the gates can be
  numbered so that each one reads only inputs, flip-flop outputs and gates numbered before it;
* the **fan-out** of every net is at most a limit (from the data sheet of the logic family);
* the **truth table** holds: for each row (inputs and present state), the outputs and the next
  state are those given.

The model numbers the nets: first the inputs `0, …, nIn − 1`, then the flip-flop outputs
`nIn, …, nIn + nFF − 1` (the present state), then one net per gate, in order. A schematic with
one driver per net and no combinational loop can be numbered so (the reader refuses the
others, naming the problem).

## Main definitions

* `Netlist.Op`, `Op.eval`: the gate types.
* `Netlist.Circuit`, `Circuit.orderedB`: the netlist, and the check that each gate reads only
  nets numbered before it.
* `Circuit.Consistent`: a value on every net that obeys every gate, for given inputs and state.
* `Circuit.fanoutOk`, `Circuit.tableOk`, `Circuit.completeB`: the fan-out and truth-table
  checks, and the check that the table lists every input and state.
* `Circuit.Timing`, `Circuit.Settles`, `Circuit.arrivalOk`: timing data (the longest delay of
  each gate), settling times that obey them, and the checker's arrival times.

## Main statements

* `Circuit.determined`: **with no combinational loop, the inputs and the state fix the value of
  every net**: two consistent values agree everywhere.
* `Circuit.fanout_le`: every net feeds at most the limit.
* `Circuit.table_holds`: **for each row of the truth table, every consistent value gives the
  outputs and the next state of the row**.
* `Circuit.complete_holds`: **with a complete table, the schematic does exactly what the table
  says, for every input and state**.
* `Circuit.settled_by`, `Circuit.setup_met`, `Circuit.outputs_in_time`: **static timing**: for
  any delays within the data, every net has settled by its arrival time, so every flip-flop
  input settles before the set-up time, and every output by its required time.
* `Circuit.changes_after`, `Circuit.hold_met`: with the shortest delays, no net changes before
  its earliest time, so every flip-flop input holds still for the hold time.

## Implementation notes

Logic values, and timing with the longest and shortest gate delays from the data sheets. The
clock is taken to reach every flip-flop at the same time. Not modelled: clock skew, glitches,
voltage levels, loading currents and metastability. A table that is not complete proves only
its own rows.

## Tags

logic, netlist, schematic, combinational loop, fan-out, truth table, flip-flop

## Summary

- Contents: logic schematics (netlists)
- Results: **one driver per net, no loop without a flip-flop, so the inputs and the state fix every
  net**; fan-out within a limit; **each row of the truth or state table holds**

## Field

ANZSRC 2020 `400902`
-/

@[expose] public section

namespace Englib

namespace Netlist

namespace Circuit

variable (C : Circuit)

variable {C}

/-- What `orderedB` gives: each gate reads earlier nets. -/
theorem reads_lt (h : C.orderedB = true) {k : ℕ} (hk : k < C.gates.length) {i : ℕ}
    (hi : i ∈ (C.gates.getD k default).2) : i < C.base + k := by
  simp only [orderedB, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  exact h.1.1.2 k hk i hi

/-- **No combinational loop, so the inputs and the state fix every net**: two values that obey
every gate, for the same inputs and state, agree on every net. -/
theorem determined (h : C.orderedB = true) {x st w w' : ℕ → Bool} (hw : C.Consistent x st w)
    (hw' : C.Consistent x st w') : ∀ i < C.size, w i = w' i := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    by_cases h1 : i < C.nIn
    · rw [hw.1 i h1, hw'.1 i h1]
    by_cases h2 : i < C.base
    · obtain ⟨j, rfl⟩ : ∃ j, i = C.nIn + j := ⟨i - C.nIn, by omega⟩
      have hj : j < C.nFF := by unfold base at h2; omega
      rw [hw.2.1 j hj, hw'.2.1 j hj]
    obtain ⟨k, rfl⟩ : ∃ k, i = C.base + k := ⟨i - C.base, by omega⟩
    have hk : k < C.gates.length := by unfold size at hi; omega
    rw [hw.2.2 k hk, hw'.2.2 k hk]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    have := reads_lt h hk hj
    exact ih j this (by unfold size at hi ⊢; omega)

/-! ### Fan-out -/

variable (C)

variable {C}

/-- With `fanoutOk`, every net feeds at most `maxF` inputs. -/
theorem fanout_le {maxF : ℕ} (h : C.fanoutOk maxF = true) {i : ℕ} (hi : i < C.size) :
    C.fanout i ≤ maxF := by
  simp only [fanoutOk, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h i hi

/-! ### Truth table -/

variable (C)

variable {C}

/-- `consistentB` is `Consistent`. -/
theorem consistent_of {x st : List Bool} {a : Array Bool} (h : C.consistentB x st a = true) :
    C.Consistent (x.getD · false) (st.getD · false) (a.getD · false) := by
  simp only [consistentB, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- **The truth table holds**: for each row, every value on the nets that obeys every gate (for
the row's inputs and state) gives the row's outputs and next state. -/
theorem table_holds {rows : List Row} (h : C.tableOk rows = true) {r : Row} (hr : r ∈ rows)
    {w : ℕ → Bool} (hw : C.Consistent (r.x.getD · false) (r.st.getD · false) w) :
    C.outs.map w = r.out ∧ C.ffD.map w = r.next := by
  simp only [tableOk, Bool.and_eq_true, List.all_eq_true] at h
  have hrow := h.2 r hr
  simp only [rowOk, Bool.and_eq_true, beq_iff_eq] at hrow
  obtain ⟨⟨hc, ho⟩, hn⟩ := hrow
  have hd := determined h.1 hw (consistent_of hc)
  have ho' := h.1
  simp only [orderedB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ho'
  constructor
  · rw [← ho]
    exact List.map_congr_left fun i hi => hd i (ho'.2 i hi)
  · rw [← hn]
    exact List.map_congr_left fun i hi => hd i (ho'.1.2 i hi)

/-! ### A complete table -/

/-- Every list of bits is in `allBits` of its length. -/
theorem mem_allBits : ∀ l : List Bool, l ∈ allBits l.length
  | [] => by simp [allBits]
  | b :: l => by
    simp only [allBits, List.length_cons, List.mem_flatMap, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false]
    exact ⟨b, by cases b <;> simp, l, mem_allBits l, rfl⟩

variable (C)

variable {C}

/-- With a complete table, every input and state of the right lengths has its row. -/
theorem row_of_complete {rows : List Row} (h : C.completeB rows = true) {x st : List Bool}
    (hx : x.length = C.nIn) (hs : st.length = C.nFF) :
    ∃ r ∈ rows, r.x = x ∧ r.st = st := by
  simp only [completeB, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  have hm : x ++ st ∈ rows.map (fun r => r.x ++ r.st) := by
    rw [h.2, ← hx, ← hs, ← List.length_append]
    exact mem_allBits _
  obtain ⟨r, hr, he⟩ := List.mem_map.1 hm
  have hl : r.x.length = x.length := by rw [h.1 r hr, hx]
  obtain ⟨h1, h2⟩ := List.append_inj he hl
  exact ⟨r, hr, h1, h2⟩

/-- **A complete table holds for every input**: for any inputs and state of the right lengths,
the table has a row for them, and every value on the nets that obeys every gate gives that
row's outputs and next state. So the schematic does exactly what the table says. -/
theorem complete_holds {rows : List Row} (h : C.tableOk rows = true)
    (hc : C.completeB rows = true) {x st : List Bool} (hx : x.length = C.nIn)
    (hs : st.length = C.nFF) :
    ∃ r ∈ rows, r.x = x ∧ r.st = st ∧ ∀ w : ℕ → Bool,
      C.Consistent (x.getD · false) (st.getD · false) w →
        C.outs.map w = r.out ∧ C.ffD.map w = r.next := by
  obtain ⟨r, hr, rfl, rfl⟩ := row_of_complete hc hx hs
  exact ⟨r, hr, rfl, rfl, fun w hw => table_holds h hr hw⟩

/-! ### Timing -/

variable (C)

variable {C}

/-- **Every net has settled by its arrival time**, whatever the real delays within the data:
for any settling times `T` the timing data allow, `T i ≤ arr i`. -/
theorem settled_by (h : C.orderedB = true) {D : Timing} {arr : ℕ → ℚ}
    (ha : C.arrivalOk D arr = true) {T : ℕ → ℚ} (hT : C.Settles D T) :
    ∀ i < C.size, T i ≤ arr i := by
  simp only [arrivalOk, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at ha
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    by_cases hb : i < C.base
    · exact (hT.1 i hb).trans (ha.1 i hb)
    obtain ⟨k, rfl⟩ : ∃ k, i = C.base + k := ⟨i - C.base, by omega⟩
    have hk : k < C.gates.length := by unfold size at hi; omega
    have := hT.2 k hk (arr (C.base + k) - D.delay k) fun j hj => by
      have hjl := reads_lt h hk hj
      have := ih j hjl (by unfold size at hi ⊢; omega)
      have := ha.2 k hk j hj
      linarith
    linarith

/-- **Set-up time met**: if the arrival time at every flip-flop input is at most
`period − setup`, then for any settling times the data allow, every flip-flop input has settled
`setup` before the next clock edge. -/
theorem setup_met (h : C.orderedB = true) {D : Timing} {arr : ℕ → ℚ}
    (ha : C.arrivalOk D arr = true) {period setup : ℚ}
    (hp : C.ffD.all (fun j => decide (arr j + setup ≤ period)) = true) {T : ℕ → ℚ}
    (hT : C.Settles D T) : ∀ j ∈ C.ffD, T j + setup ≤ period := by
  intro j hj
  have hs := h
  simp only [orderedB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
  have h1 := settled_by h ha hT j (hs.1.2 j hj)
  simp only [List.all_eq_true, decide_eq_true_eq] at hp
  linarith [hp j hj]

/-- **Outputs in time**: if the arrival time at every output is at most `required`, then for any
settling times the data allow, every output has settled by `required`. -/
theorem outputs_in_time (h : C.orderedB = true) {D : Timing} {arr : ℕ → ℚ}
    (ha : C.arrivalOk D arr = true) {required : ℚ}
    (hr : C.outs.all (fun j => decide (arr j ≤ required)) = true) {T : ℕ → ℚ}
    (hT : C.Settles D T) : ∀ j ∈ C.outs, T j ≤ required := by
  intro j hj
  have hs := h
  simp only [orderedB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
  have h1 := settled_by h ha hT j (hs.2 j hj)
  simp only [List.all_eq_true, decide_eq_true_eq] at hr
  linarith [hr j hj]

/-! ### Hold times: the shortest delays -/

variable (C)

variable {C}

/-- **No net changes before its earliest time**: for any change times the shortest delays
allow, `early i ≤ E i`. -/
theorem changes_after (h : C.orderedB = true) {D : Timing} {early : ℕ → ℚ}
    (he : C.earlyOk D early = true) {E : ℕ → ℚ} (hE : C.ChangesAfter D E) :
    ∀ i < C.size, early i ≤ E i := by
  simp only [earlyOk, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at he
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    by_cases hb : i < C.base
    · exact (he.1 i hb).trans (hE.1 i hb)
    obtain ⟨k, rfl⟩ : ∃ k, i = C.base + k := ⟨i - C.base, by omega⟩
    have hk : k < C.gates.length := by unfold size at hi; omega
    have := hE.2 k hk (early (C.base + k) - D.delay k) fun j hj => by
      have hjl := reads_lt h hk hj
      have := ih j hjl (by unfold size at hi ⊢; omega)
      have := he.2 k hk j hj
      linarith
    linarith

/-- **Hold time met**: if the earliest time at every flip-flop input is at least `hold`, then
for any change times the shortest delays allow, no flip-flop input changes within `hold` after
the clock edge. -/
theorem hold_met (h : C.orderedB = true) {D : Timing} {early : ℕ → ℚ}
    (he : C.earlyOk D early = true) {hold : ℚ}
    (hh : C.ffD.all (fun j => decide (hold ≤ early j)) = true) {E : ℕ → ℚ}
    (hE : C.ChangesAfter D E) : ∀ j ∈ C.ffD, hold ≤ E j := by
  intro j hj
  have hs := h
  simp only [orderedB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
  have h1 := changes_after h he hE j (hs.1.2 j hj)
  simp only [List.all_eq_true, decide_eq_true_eq] at hh
  linarith [hh j hj]

end Circuit

end Netlist

end Englib
