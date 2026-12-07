/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib.Cert.Basic
import Englib.Electronics.Netlist

/-!
# Logic-schematic certificates (JSON)

A `logic-schematic` certificate lists the gates and flip-flops of a logic schematic, with the
nets they read and drive, as exported from the schematic editor (a netlist; never the drawing
itself). The checker proves that every net has exactly one driver, that every loop passes
through a flip-flop, that no net feeds more inputs than the fan-out limit, and that each row of
the truth table (or state table) holds.

```json
{ "kind": "logic-schematic", "inputs": ["A", "B"], "outputs": ["S", "C"],
  "gates": [{"id": "U1A", "type": "xor", "inputs": ["A", "B"], "output": "S"},
            {"id": "U2A", "type": "and", "inputs": ["A", "B"], "output": "C"}],
  "maxFanout": 10,
  "table": [{"inputs": "11", "outputs": "01"}] }
```

Gate types: `and`, `or`, `nand`, `nor`, `xor`, `xnor` (two inputs or more), `not`, `buf` (one
input). A D flip-flop is `{"id": "U5A", "d": "N3", "q": "Q0"}` in `flipFlops`; its output is
part of the state. A row of `table` gives `inputs` and `state` (strings of `0` and `1`, in the
order of `inputs` and `flipFlops`), then the `outputs` and the `next` state expected.

## Main definitions

* `Cert.LogicSchematicLit`, `Cert.VerifiedLogicSchematic`, `Cert.verifyLogicSchematicJson`.

## Main statements

* `Cert.VerifiedLogicSchematic.determined`, `fanout_le`, `table_holds`.

## Tags

certificate, JSON, logic, schematic, netlist, truth table
-/

open Lean

namespace Englib.Cert

/-- A gate (untrusted). -/
structure LogicGateLit where
  /-- Its reference on the schematic (`"U3B"`). -/
  id : String
  /-- `"and"`, `"or"`, `"nand"`, `"nor"`, `"xor"`, `"xnor"`, `"not"` or `"buf"`. -/
  type : String
  /-- The nets it reads. -/
  inputs : Array String
  /-- The net it drives. -/
  output : String
  deriving FromJson, ToJson, Inhabited

/-- A D flip-flop (untrusted). -/
structure FlipFlopLit where
  /-- Its reference on the schematic. -/
  id : String
  /-- The net it stores (its D input). -/
  d : String
  /-- The net it drives (its Q output). -/
  q : String
  deriving FromJson, ToJson, Inhabited

/-- A row of the truth table or state table (untrusted). -/
structure LogicRowLit where
  /-- The inputs, as `0` and `1`, in the order of `inputs`. -/
  inputs : String
  /-- The present state, in the order of `flipFlops` (empty if left out). -/
  state : Option String := none
  /-- The outputs expected, in the order of `outputs`. -/
  outputs : String
  /-- The next state expected (empty if left out). -/
  next : Option String := none
  deriving FromJson, ToJson, Inhabited

/-- Raw (untrusted) certificate. -/
structure LogicSchematicLit where
  /-- Must be `"logic-schematic"`. -/
  kind : String
  /-- Where the data came from, for the record only. -/
  source : Option String := none
  /-- The input nets. -/
  inputs : Array String
  /-- The output nets. -/
  outputs : Array String
  /-- The gates. -/
  gates : Array LogicGateLit
  /-- The D flip-flops (none if left out). -/
  flipFlops : Option (Array FlipFlopLit) := none
  /-- The largest number of inputs a net may feed (from the logic family's data sheet). -/
  maxFanout : Option Nat := none
  /-- Rows of the truth table or state table to check (none if left out). -/
  table : Option (Array LogicRowLit) := none
  deriving FromJson, ToJson

/-- A checked certificate. -/
structure VerifiedLogicSchematic where
  /-- The netlist, numbered. -/
  C : Netlist.Circuit
  /-- The fan-out limit, if given. -/
  maxFanout : Option ℕ
  /-- The rows checked. -/
  rows : List Netlist.Circuit.Row
  /-- **Proof**: no combinational loop, one driver per net. -/
  ordered : C.orderedB = true
  /-- **Proof**: the fan-out check. -/
  fan : ∀ m, maxFanout = some m → C.fanoutOk m = true
  /-- **Proof**: the truth table. -/
  table : C.tableOk rows = true

namespace VerifiedLogicSchematic

variable (V : VerifiedLogicSchematic)

/-- **The inputs and the state fix every net** (no combinational loop). -/
theorem determined {x st w w' : ℕ → Bool} (hw : V.C.Consistent x st w)
    (hw' : V.C.Consistent x st w') : ∀ i < V.C.size, w i = w' i :=
  Netlist.Circuit.determined V.ordered hw hw'

/-- **Every net feeds at most the fan-out limit.** -/
theorem fanout_le {m : ℕ} (hm : V.maxFanout = some m) {i : ℕ} (hi : i < V.C.size) :
    V.C.fanout i ≤ m :=
  Netlist.Circuit.fanout_le (V.fan m hm) hi

/-- **Each row of the table holds** for every value on the nets that obeys every gate. -/
theorem table_holds {r : Netlist.Circuit.Row} (hr : r ∈ V.rows) {w : ℕ → Bool}
    (hw : V.C.Consistent (r.x.getD · false) (r.st.getD · false) w) :
    V.C.outs.map w = r.out ∧ V.C.ffD.map w = r.next :=
  Netlist.Circuit.table_holds V.table hr hw

end VerifiedLogicSchematic

/-- The gate type named `s`. -/
def logicOp? : String → Option Netlist.Op
  | "and" => some .and | "or" => some .or | "nand" => some .nand | "nor" => some .nor
  | "xor" => some .xor | "xnor" => some .xnor | "not" => some .not | "buf" => some .buf
  | _ => none

/-- Read a string of `0` and `1` of length `len`. -/
def bitsOf (what : String) (s : String) (len : ℕ) : Except String (List Bool) := do
  let l := s.toList
  unless l.length = len do throw s!"{what}: \"{s}\" should have {len} digits"
  l.mapM fun ch =>
    if ch = '0' then pure false else if ch = '1' then pure true
    else throw s!"{what}: \"{s}\" should have only 0 and 1"

/-- Show bits as a string of `0` and `1`. -/
def showBits (l : List Bool) : String := String.ofList (l.map fun b => if b then '1' else '0')

/-- Validate a raw `logic-schematic` certificate. -/
def verifyLogicSchematic (c : LogicSchematicLit) : Except String VerifiedLogicSchematic := do
  unless c.kind = "logic-schematic" do
    throw s!"kind: expected \"logic-schematic\", got \"{c.kind}\""
  let ffs := c.flipFlops.getD #[]
  -- Drivers: the inputs, the flip-flops and the gates.
  let drivers : Array (String × String) :=
    c.inputs.map (fun s => (s, s!"input {s}")) ++ ffs.map (fun f => (f.q, f.id)) ++
      c.gates.map fun g => (g.output, g.id)
  for d in drivers, i in [0:drivers.size] do
    if let some e := (drivers.extract 0 i).find? (·.1 = d.1) then
      throw s!"net {d.1}: two drivers, {e.2} and {d.2}. Two outputs are shorted together"
  for g in c.gates do
    let some op := logicOp? g.type
      | throw s!"gate {g.id}: type must be and, or, nand, nor, xor, xnor, not or buf, \
          not \"{g.type}\""
    if op = .not || op = .buf then
      unless g.inputs.size = 1 do throw s!"gate {g.id}: a {g.type} gate has one input"
    else
      unless 2 ≤ g.inputs.size do throw s!"gate {g.id}: a {g.type} gate has two inputs or more"
  let driven := drivers.map (·.1)
  let undriven (what net : String) : Except String Unit := do
    unless driven.contains net do
      throw s!"{what}: reads the net {net}, which nothing drives (a floating input)"
  for g in c.gates do
    for s in g.inputs do undriven s!"gate {g.id}" s
  for f in ffs do undriven s!"flip-flop {f.id}" f.d
  for s in c.outputs do undriven s!"output {s}" s
  -- Order the gates: each reads only inputs, flip-flop outputs and gates placed before it.
  let mut known : Array String := c.inputs ++ ffs.map (·.q)
  let mut order : Array ℕ := #[]
  let mut left : List ℕ := List.range c.gates.size
  while !left.isEmpty do
    let ready := left.filter fun k => c.gates[k]!.inputs.all known.contains
    if ready.isEmpty then
      let names := left.map fun k => c.gates[k]!.id
      throw s!"combinational loop: the gates {names} read each other's outputs with no \
        flip-flop in between"
    for k in ready do
      order := order.push k
      known := known.push c.gates[k]!.output
    left := left.filter fun k => !ready.contains k
  let idx (s : String) : ℕ := (known.idxOf? s).getD known.size
  let gates := order.toList.map fun k =>
    let g := c.gates[k]!
    (((logicOp? g.type).getD .buf), g.inputs.toList.map idx)
  let C : Netlist.Circuit :=
    { nIn := c.inputs.size, nFF := ffs.size, gates := gates,
      ffD := ffs.toList.map (idx ·.d), outs := c.outputs.toList.map idx }
  -- Fan-out, with messages.
  if let some m := c.maxFanout then
    for i in [0:C.size] do
      unless decide (C.fanout i ≤ m) do
        throw s!"net {known[i]!}: feeds {C.fanout i} inputs, more than the fan-out limit {m}"
  -- Truth table, with messages.
  let rows ← (c.table.getD #[]).toList.mapM fun r => do
    let what := s!"table row {r.inputs}/{r.state.getD ""}"
    pure ({ x := ← bitsOf what r.inputs c.inputs.size, st := ← bitsOf what (r.state.getD "") C.nFF,
            out := ← bitsOf what r.outputs c.outputs.size,
            next := ← bitsOf what (r.next.getD "") C.nFF } : Netlist.Circuit.Row)
  for r in rows do
    unless C.rowOk r do
      let a := C.fill r.x r.st
      let got := showBits (C.outs.map (a.getD · false))
      let st := if C.nFF = 0 then "" else s!", state {showBits r.st}"
      let nx := if C.nFF = 0 then "" else
        s!" (next state {showBits (C.ffD.map (a.getD · false))}; the table says \
          {showBits r.next})"
      throw s!"table row with inputs {showBits r.x}{st}: the schematic gives outputs {got}, but \
        the table says {showBits r.out}{nx}"
  if h : C.orderedB = true ∧ C.tableOk rows = true then
    if hf : ∀ m, c.maxFanout = some m → C.fanoutOk m = true then
      pure ⟨C, c.maxFanout, rows, h.1, hf, h.2⟩
    else throw "the fan-out check failed"
  else
    throw "the check failed"

/-- Parse a JSON string and `verifyLogicSchematic` it. -/
def verifyLogicSchematicJson (s : String) : Except String VerifiedLogicSchematic := do
  let j ← Json.parse s
  let c ← fromJson? (α := LogicSchematicLit) j
  verifyLogicSchematic c

end Englib.Cert
