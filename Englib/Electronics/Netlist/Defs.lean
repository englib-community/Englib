/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Logic schematics: one driver per net, no loop without a flip-flop, the truth table holds: definitions

The definitions of `Englib.Electronics.Netlist` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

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
  nIn : Nat
  /-- Number of D flip-flops. -/
  nFF : Nat
  /-- The gates, in order: the type and the nets read. -/
  gates : List (Op × List Nat)
  /-- The net each flip-flop stores (its D input). -/
  ffD : List Nat
  /-- The output nets. -/
  outs : List Nat
  deriving Inhabited

namespace Circuit

variable (C : Circuit)

/-- The first gate net. -/
def base : Nat := C.nIn + C.nFF

/-- The number of nets. -/
def size : Nat := C.base + C.gates.length

/-- Every gate reads only nets numbered before its own, and every flip-flop and output reads a
net that exists. This is "no combinational loop, and no floating input". -/
def orderedB : Bool :=
  C.ffD.length == C.nFF &&
  (List.range C.gates.length).all (fun k => (C.gates.getD k default).2.all (· < C.base + k)) &&
  C.ffD.all (· < C.size) && C.outs.all (· < C.size)

/-- `w` gives a value to every net that agrees with the inputs `x`, the state `st`, and every
gate. -/
def Consistent (x st w : Nat → Bool) : Prop :=
  (∀ i < C.nIn, w i = x i) ∧ (∀ j < C.nFF, w (C.nIn + j) = st j) ∧
    ∀ k < C.gates.length,
      w (C.base + k) = (C.gates.getD k default).1.eval ((C.gates.getD k default).2.map w)

variable {C}

variable (C)

/-- How many gate inputs and flip-flop inputs read net `i`. -/
def fanout (i : Nat) : Nat := (C.gates.map fun g => g.2.count i).sum + C.ffD.count i

/-- Every net feeds at most `maxF` inputs. -/
def fanoutOk (maxF : Nat) : Bool := (List.range C.size).all fun i => decide (C.fanout i ≤ maxF)

variable {C}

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

/-- Every list of `k` bits, in counting order (the first bit changes slowest). -/
def allBits : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => [false, true].flatMap fun b => (allBits k).map (b :: ·)

variable (C)

/-- The table lists every input and state exactly once, in counting order (the inputs first,
then the state). -/
def completeB (rows : List Row) : Bool :=
  rows.all (fun r => r.x.length == C.nIn) &&
    rows.map (fun r => r.x ++ r.st) == allBits (C.nIn + C.nFF)

variable {C}

/-- Timing data: when each input and flip-flop output settles after the clock edge (`src`, for
nets below `base`), and the longest delay of each gate (`delay k` for gate `k`), in one time
unit (ns). -/
structure Timing where
  /-- When net `i` (an input or a flip-flop output) settles, at the latest. -/
  src : Nat → Rat
  /-- The longest delay of gate `k`, from its last input settling to its output settling. -/
  delay : Nat → Rat

/-- `T` gives, for every net, a time when it has settled, as the timing data allow: sources
settle by `src`, and a gate settles at most `delay` after all its inputs have. -/
def Settles (D : Timing) (T : Nat → Rat) : Prop :=
  (∀ i < C.base, T i ≤ D.src i) ∧
    ∀ k < C.gates.length, ∀ M : Rat, (∀ j ∈ (C.gates.getD k default).2, T j ≤ M) →
      T (C.base + k) ≤ M + D.delay k

variable (C)

/-- The checker's arrival times `arr` are late enough: at least `src` at the sources, and for
each gate at least the delay after each input's arrival. -/
def arrivalOk (D : Timing) (arr : Nat → Rat) : Bool :=
  (List.range C.base).all (fun i => decide (D.src i ≤ arr i)) &&
    (List.range C.gates.length).all fun k =>
      (C.gates.getD k default).2.all fun j => decide (arr j + D.delay k ≤ arr (C.base + k))

variable {C}

/-- `E` gives, for every net, the earliest time it can start to change after the clock edge, as
the shortest delays `D` allow: sources not before `src`, and a gate not before `delay` after the
earliest of its inputs. -/
def ChangesAfter (D : Timing) (E : Nat → Rat) : Prop :=
  (∀ i < C.base, D.src i ≤ E i) ∧
    ∀ k < C.gates.length, ∀ m : Rat, (∀ j ∈ (C.gates.getD k default).2, m ≤ E j) →
      m + D.delay k ≤ E (C.base + k)

variable (C)

/-- The checker's earliest times `early` are early enough: at most `src` at the sources, and
for each gate at most its shortest delay after each input's earliest time. -/
def earlyOk (D : Timing) (early : Nat → Rat) : Bool :=
  (List.range C.base).all (fun i => decide (early i ≤ D.src i)) &&
    (List.range C.gates.length).all fun k =>
      (C.gates.getD k default).2.all fun j => decide (early (C.base + k) ≤ early j + D.delay k)

variable {C}

end Circuit

end Netlist

end Englib

