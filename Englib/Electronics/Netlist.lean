/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Mathlib.Data.List.Basic
import Mathlib.Order.Basic

/-!
# Logic schematics: one driver per net, no loop without a flip-flop, the truth table holds

A logic schematic as a netlist: primary inputs, gates (AND, OR, NAND, NOR, XOR, XNOR, NOT,
buffer) and D flip-flops, joined by nets. The checks an engineer makes on the schematic:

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
* `Circuit.fanoutOk`, `Circuit.tableOk`: the fan-out and truth-table checks.

## Main statements

* `Circuit.determined`: **with no combinational loop, the inputs and the state fix the value of
  every net**: two consistent values agree everywhere.
* `Circuit.fanout_le`: every net feeds at most the limit.
* `Circuit.table_holds`: **for each row of the truth table, every consistent value gives the
  outputs and the next state of the row**.

## Implementation notes

Logic values only: timing (set-up and hold times, glitches, races), voltage levels, loading
currents and metastability are not modelled. The check evaluates each row of the table; it does
not claim that the table covers every input.

## Tags

logic, netlist, schematic, combinational loop, fan-out, truth table, flip-flop
-/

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

end Circuit

end Netlist

end Englib
