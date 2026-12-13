/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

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

/-- A gate type. -/
inductive Op
  /-- AND. -/
  | and
  /-- OR. -/
  | or
  /-- NAND. -/
  | nand
  /-- NOR. -/
  | nor
  /-- XOR (odd parity). -/
  | xor
  /-- XNOR (even parity). -/
  | xnor
  /-- NOT (one input). -/
  | not
  /-- Buffer (one input). -/
  | buf
  /-- Multiplexer, inputs `[a, b, s]`: `b` when `s` is 1, else `a`. -/
  | mux
  /-- The constant 0 (no input). -/
  | zero
  /-- The constant 1 (no input). -/
  | one
  deriving DecidableEq, Repr, Inhabited

/-- The output of a gate for the values on its inputs. -/
def Op.eval : Op → List Bool → Bool
  | .and, l => l.all id
  | .or, l => l.any id
  | .nand, l => !l.all id
  | .nor, l => !l.any id
  | .xor, l => l.foldl Bool.xor false
  | .xnor, l => !l.foldl Bool.xor false
  | .not, l => !l.headD false
  | .buf, l => l.headD false
  | .mux, l => if l.getD 2 false then l.getD 1 false else l.getD 0 false
  | .zero, _ => false
  | .one, _ => true

/-- A netlist. Nets `0, …, nIn − 1` are the inputs; nets `nIn, …, nIn + nFF − 1` are the
outputs of the flip-flops (the present state); gate `k` drives net `nIn + nFF + k` and reads
the nets of its list. Flip-flop `j` stores the net `ffD[j]`; the outputs are the nets `outs`. -/
structure Circuit where
  /-- Number of inputs. -/
  nIn : ℕ
  /-- Number of D flip-flops. -/
  nFF : ℕ
  /-- The gates, in order: the type and the nets read. -/
  gates : List (Op × List ℕ)
  /-- The net each flip-flop stores (its D input). -/
  ffD : List ℕ
  /-- The output nets. -/
  outs : List ℕ
  deriving Inhabited

namespace Circuit

variable (C : Circuit)

/-- The first gate net. -/
def base : ℕ := C.nIn + C.nFF

/-- The number of nets. -/
def size : ℕ := C.base + C.gates.length

/-- Every gate reads only nets numbered before its own, and every flip-flop and output reads a
net that exists. This is "no combinational loop, and no floating input". -/
def orderedB : Bool :=
  C.ffD.length == C.nFF &&
  (List.range C.gates.length).all (fun k => (C.gates.getD k default).2.all (· < C.base + k)) &&
  C.ffD.all (· < C.size) && C.outs.all (· < C.size)

/-- `w` gives a value to every net that agrees with the inputs `x`, the state `st`, and every
gate. -/
def Consistent (x st w : ℕ → Bool) : Prop :=
  (∀ i < C.nIn, w i = x i) ∧ (∀ j < C.nFF, w (C.nIn + j) = st j) ∧
    ∀ k < C.gates.length,
      w (C.base + k) = (C.gates.getD k default).1.eval ((C.gates.getD k default).2.map w)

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

/-- How many gate inputs and flip-flop inputs read net `i`. -/
def fanout (i : ℕ) : ℕ := (C.gates.map fun g => g.2.count i).sum + C.ffD.count i

/-- Every net feeds at most `maxF` inputs. -/
def fanoutOk (maxF : ℕ) : Bool := (List.range C.size).all fun i => decide (C.fanout i ≤ maxF)

variable {C}

/-- With `fanoutOk`, every net feeds at most `maxF` inputs. -/
theorem fanout_le {maxF : ℕ} (h : C.fanoutOk maxF = true) {i : ℕ} (hi : i < C.size) :
    C.fanout i ≤ maxF := by
  simp only [fanoutOk, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h i hi

/-! ### Truth table -/

/-- A row of a truth table (or a state table): the inputs and the present state, then the
outputs and the next state. -/
structure Row where
  /-- The inputs. -/
  x : List Bool
  /-- The present state (the flip-flop outputs). -/
  st : List Bool
  /-- The outputs. -/
  out : List Bool
  /-- The next state (the flip-flop inputs). -/
  next : List Bool
  deriving Inhabited

variable (C)

/-- The value of every net for the inputs `x` and the state `st`, computed in one pass. The
checker does not trust it: `consistentB` checks it gate by gate. -/
def fill (x st : List Bool) : Array Bool :=
  C.gates.foldl (fun a g => a.push (g.1.eval (g.2.map fun j => a.getD j false)))
    ((List.range C.nIn).map (x.getD · false) ++ (List.range C.nFF).map (st.getD · false)).toArray

/-- The values `a` obey the inputs, the state and every gate. -/
def consistentB (x st : List Bool) (a : Array Bool) : Bool :=
  (List.range C.nIn).all (fun i => a.getD i false == x.getD i false) &&
  (List.range C.nFF).all (fun j => a.getD (C.nIn + j) false == st.getD j false) &&
  (List.range C.gates.length).all fun k =>
    a.getD (C.base + k) false ==
      (C.gates.getD k default).1.eval ((C.gates.getD k default).2.map (a.getD · false))

/-- The check of one row: the computed values obey every gate, and give the row's outputs and
next state. -/
def rowOk (r : Row) : Bool :=
  let a := C.fill r.x r.st
  C.consistentB r.x r.st a && C.outs.map (a.getD · false) == r.out &&
    C.ffD.map (a.getD · false) == r.next

/-- The check of a whole table. -/
def tableOk (rows : List Row) : Bool := C.orderedB && rows.all C.rowOk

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

/-- Every list of `k` bits, in counting order (the first bit changes slowest). -/
def allBits : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => [false, true].flatMap fun b => (allBits k).map (b :: ·)

/-- Every list of bits is in `allBits` of its length. -/
theorem mem_allBits : ∀ l : List Bool, l ∈ allBits l.length
  | [] => by simp [allBits]
  | b :: l => by
    simp only [allBits, List.length_cons, List.mem_flatMap, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false]
    exact ⟨b, by cases b <;> simp, l, mem_allBits l, rfl⟩

variable (C)

/-- The table lists every input and state exactly once, in counting order (the inputs first,
then the state). -/
def completeB (rows : List Row) : Bool :=
  rows.all (fun r => r.x.length == C.nIn) &&
    rows.map (fun r => r.x ++ r.st) == allBits (C.nIn + C.nFF)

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

/-- Timing data: when each input and flip-flop output settles after the clock edge (`src`, for
nets below `base`), and the longest delay of each gate (`delay k` for gate `k`), in one time
unit (ns). -/
structure Timing where
  /-- When net `i` (an input or a flip-flop output) settles, at the latest. -/
  src : ℕ → ℚ
  /-- The longest delay of gate `k`, from its last input settling to its output settling. -/
  delay : ℕ → ℚ

/-- `T` gives, for every net, a time when it has settled, as the timing data allow: sources
settle by `src`, and a gate settles at most `delay` after all its inputs have. -/
def Settles (D : Timing) (T : ℕ → ℚ) : Prop :=
  (∀ i < C.base, T i ≤ D.src i) ∧
    ∀ k < C.gates.length, ∀ M : ℚ, (∀ j ∈ (C.gates.getD k default).2, T j ≤ M) →
      T (C.base + k) ≤ M + D.delay k

variable (C)

/-- The checker's arrival times `arr` are late enough: at least `src` at the sources, and for
each gate at least the delay after each input's arrival. -/
def arrivalOk (D : Timing) (arr : ℕ → ℚ) : Bool :=
  (List.range C.base).all (fun i => decide (D.src i ≤ arr i)) &&
    (List.range C.gates.length).all fun k =>
      (C.gates.getD k default).2.all fun j => decide (arr j + D.delay k ≤ arr (C.base + k))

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

/-- `E` gives, for every net, the earliest time it can start to change after the clock edge, as
the shortest delays `D` allow: sources not before `src`, and a gate not before `delay` after the
earliest of its inputs. -/
def ChangesAfter (D : Timing) (E : ℕ → ℚ) : Prop :=
  (∀ i < C.base, D.src i ≤ E i) ∧
    ∀ k < C.gates.length, ∀ m : ℚ, (∀ j ∈ (C.gates.getD k default).2, m ≤ E j) →
      m + D.delay k ≤ E (C.base + k)

variable (C)

/-- The checker's earliest times `early` are early enough: at most `src` at the sources, and
for each gate at most its shortest delay after each input's earliest time. -/
def earlyOk (D : Timing) (early : ℕ → ℚ) : Bool :=
  (List.range C.base).all (fun i => decide (early i ≤ D.src i)) &&
    (List.range C.gates.length).all fun k =>
      (C.gates.getD k default).2.all fun j => decide (early (C.base + k) ≤ early j + D.delay k)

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
