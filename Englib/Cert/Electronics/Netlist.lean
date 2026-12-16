/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Electronics.Netlist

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
input), `mux` (inputs `[a, b, select]`: `b` when `select` is 1, else `a`), `zero` and `one`
(constants, no input). A D flip-flop is `{"id": "U5A", "d": "N3", "q": "Q0"}` in
`flipFlops`; its output is part of the state. A row of `table` gives `inputs` and `state`
(strings of `0` and `1`, in the order of `inputs` and `flipFlops`), then the `outputs` and the
`next` state expected.

## Main definitions

* `Cert.LogicSchematicLit`, `Cert.VerifiedLogicSchematic`, `Cert.verifyLogicSchematicJson`.

## Main statements

* `Cert.VerifiedLogicSchematic.determined`, `fanout_le`, `table_holds`.

## Tags

certificate, JSON, logic, schematic, netlist, truth table
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- A gate (untrusted). -/
structure LogicGateLit where
  /-- Its reference on the schematic (`"U3B"`). -/
  id : String
  /-- `"and"`, `"or"`, `"nand"`, `"nor"`, `"xor"`, `"xnor"`, `"not"`, `"buf"`, `"mux"`,
  `"zero"` or `"one"`. -/
  type : String
  /-- The nets it reads. -/
  inputs : Array String
  /-- The net it drives. -/
  output : String
  /-- Its longest delay, if not the one for its type in `timing.gateDelays`. -/
  delay : Option RatLit := none
  /-- Its shortest delay, if not the one for its type in `timing.gateMinDelays`. -/
  minDelay : Option RatLit := none
  deriving FromJson, ToJson, Inhabited

/-- The longest delay of one gate type (untrusted). -/
structure GateDelayLit where
  /-- The gate type (`"nand"`). -/
  type : String
  /-- Its longest delay. -/
  delay : RatLit
  deriving FromJson, ToJson, Inhabited

/-- Timing data, from the data sheets (untrusted). All times in one unit (for example ns),
counted from the clock edge. -/
structure TimingLit where
  /-- The unit, for the record only. -/
  unit : Option String := none
  /-- The clock period. -/
  period : RatLit
  /-- The set-up time of the flip-flops. -/
  setup : RatLit
  /-- When the flip-flop outputs have settled after the clock edge (clock-to-Q, at most). -/
  clockToQ : RatLit
  /-- When the inputs have settled after the clock edge, at the latest. -/
  inputDelay : RatLit
  /-- When the outputs must have settled (optional). -/
  outputRequired : Option RatLit := none
  /-- The longest delay of each gate type. -/
  gateDelays : Option (Array GateDelayLit) := none
  /-- The hold time of the flip-flops (optional: no hold check if left out). -/
  hold : Option RatLit := none
  /-- The earliest time the flip-flop outputs change after the clock edge (for the hold check).
  -/
  clockToQMin : Option RatLit := none
  /-- The earliest time the inputs change after the clock edge (for the hold check). -/
  inputDelayMin : Option RatLit := none
  /-- The shortest delay of each gate type (for the hold check). -/
  gateMinDelays : Option (Array GateDelayLit) := none
  deriving FromJson, ToJson

/-- A D flip-flop (untrusted). -/
structure FlipFlopLit where
  /-- Its reference on the schematic. -/
  id : String
  /-- The net it stores (its D input). -/
  d : String
  /-- The net it drives (its Q output). -/
  q : String
  /-- Its value after reset, 0 or 1 (read by `logic-equivalence` after reset; optional). -/
  init : Option ℕ := none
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
  /-- Timing data (optional). -/
  timing : Option TimingLit := none
  deriving FromJson, ToJson

/-- Checked hold times of a netlist `C`. -/
structure VerifiedHold (C : Netlist.Circuit) where
  /-- The shortest delays. -/
  D : Netlist.Circuit.Timing
  /-- The earliest time each net can change, computed by the checker. -/
  early : ℕ → ℚ
  /-- The hold time. -/
  hold : ℚ
  /-- The earliest change at a flip-flop input (for the report). -/
  first : ℚ
  /-- **Proof**: the earliest times are early enough. -/
  earlyOk : C.earlyOk D early = true
  /-- **Proof**: the hold check. -/
  holdOk : C.ffD.all (fun j => decide (hold ≤ early j)) = true

/-- Checked timing of a netlist `C`. -/
structure VerifiedTiming (C : Netlist.Circuit) where
  /-- The timing data. -/
  D : Netlist.Circuit.Timing
  /-- The arrival time of each net, computed by the checker. -/
  arr : ℕ → ℚ
  /-- The clock period. -/
  period : ℚ
  /-- The set-up time. -/
  setup : ℚ
  /-- When the outputs must have settled, if given. -/
  required : Option ℚ
  /-- The latest arrival at a flip-flop input (for the report). -/
  worst : ℚ
  /-- **Proof**: the arrival times are late enough. -/
  arrival : C.arrivalOk D arr = true
  /-- **Proof**: the set-up check. -/
  setupOk : C.ffD.all (fun j => decide (arr j + setup ≤ period)) = true
  /-- **Proof**: the output check. -/
  outOk : ∀ q, required = some q → C.outs.all (fun j => decide (arr j ≤ q)) = true
  /-- The checked hold times, if hold data were given. -/
  holdCheck : Option (VerifiedHold C)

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
  /-- The table lists every input and state. -/
  complete : Bool
  /-- **Proof**: what `complete` says. -/
  hcomplete : complete = true → C.completeB rows = true
  /-- The checked timing, if timing data were given. -/
  timing : Option (VerifiedTiming C)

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

/-- **A complete table holds for every input**: when `complete`, for any inputs and state of
the right lengths, the table has their row, and the schematic gives that row's outputs and next
state. -/
theorem complete_holds (hc : V.complete = true) {x st : List Bool} (hx : x.length = V.C.nIn)
    (hs : st.length = V.C.nFF) :
    ∃ r ∈ V.rows, r.x = x ∧ r.st = st ∧ ∀ w : ℕ → Bool,
      V.C.Consistent (x.getD · false) (st.getD · false) w →
        V.C.outs.map w = r.out ∧ V.C.ffD.map w = r.next :=
  Netlist.Circuit.complete_holds V.table (V.hcomplete hc) hx hs

/-- **Set-up time met**: with timing data, for any settling times within the data, every
flip-flop input has settled `setup` before the next clock edge. -/
theorem setup_met {t : VerifiedTiming V.C} (_ht : V.timing = some t) {T : ℕ → ℚ}
    (hT : V.C.Settles t.D T) : ∀ j ∈ V.C.ffD, T j + t.setup ≤ t.period :=
  Netlist.Circuit.setup_met V.ordered t.arrival t.setupOk hT

/-- **Outputs in time**: with timing data and a required time, every output has settled by
then. -/
theorem outputs_in_time {t : VerifiedTiming V.C} (_ht : V.timing = some t) {q : ℚ}
    (hq : t.required = some q) {T : ℕ → ℚ} (hT : V.C.Settles t.D T) :
    ∀ j ∈ V.C.outs, T j ≤ q :=
  Netlist.Circuit.outputs_in_time V.ordered t.arrival (t.outOk q hq) hT

/-- **Hold time met**: with hold data, for any change times the shortest delays allow, no
flip-flop input changes within the hold time after the clock edge. -/
theorem hold_met {t : VerifiedTiming V.C} (_ht : V.timing = some t) {hd : VerifiedHold V.C}
    (_hh : t.holdCheck = some hd) {E : ℕ → ℚ} (hE : V.C.ChangesAfter hd.D E) :
    ∀ j ∈ V.C.ffD, hd.hold ≤ E j :=
  Netlist.Circuit.hold_met V.ordered hd.earlyOk hd.holdOk hE

end VerifiedLogicSchematic

/-- The delay of each gate of `gs`: its own (`own`), else the one for its type in `table`. -/
def gateDelaysOf (gs : List LogicGateLit) (own : LogicGateLit → Option RatLit)
    (table : Array GateDelayLit) (what : String) : Except String (List ℚ) :=
  gs.mapM fun g => do
    let d ← match own g with
      | some d => pure d
      | none =>
        match table.find? (·.type = g.type) with
        | some d => pure d.delay
        | none => throw s!"gate {g.id}: no {what}. Give one, or one for {g.type}"
    checkVector s!"gate {g.id}: {what}" #[d] 1
    unless decide (0 ≤ d.toRat) do throw s!"gate {g.id}: the {what} must be at least 0"
    pure d.toRat

/-- Check the hold times of `C`, whose gates are those of `gs` in order. -/
def verifyHold (C : Netlist.Circuit) (gs : List LogicGateLit) (t : TimingLit) (hold : RatLit)
    (netName : ℕ → String) : Except String (VerifiedHold C) := do
  let some cq := t.clockToQMin | throw "timing: the hold check needs clockToQMin"
  let some im := t.inputDelayMin | throw "timing: the hold check needs inputDelayMin"
  for (nm, r) in [("hold", hold), ("clockToQMin", cq), ("inputDelayMin", im)] do
    checkVector s!"timing: {nm}" #[r] 1
  let delays ← gateDelaysOf gs (·.minDelay) (t.gateMinDelays.getD #[]) "shortest delay"
  let src (i : ℕ) : ℚ := if i < C.nIn then im.toRat else cq.toRat
  let D : Netlist.Circuit.Timing := ⟨src, fun k => delays.getD k 0⟩
  let mut a : Array ℚ := (Array.range C.base).map src
  for g in C.gates, k in [0:C.gates.length] do
    let m := g.2.foldl (fun acc j => min acc (a.getD j 0)) (a.getD (g.2.headD 0) 0)
    a := a.push (m + D.delay k)
  let early (i : ℕ) : ℚ := a.getD i 0
  let h := hold.toRat
  for j in C.ffD do
    unless decide (h ≤ early j) do
      throw s!"timing: a path is too fast. The net {netName j} can change \
        {showShort (early j)} after the clock edge, but must stay steady until \
        {showShort h} (the hold time of its flip-flop). Fix: add at least \
        {showShort (h - early j)} of delay on this path"
  let first := C.ffD.foldl (fun acc j => min acc (early j)) (early (C.ffD.headD 0))
  if hc : C.earlyOk D early = true ∧ C.ffD.all (fun j => decide (h ≤ early j)) = true then
    pure ⟨D, early, h, first, hc.1, hc.2⟩
  else throw "timing: the hold check failed"

/-- The slowest path to net `j`: the nets from an input or a flip-flop output to `j`, going back
each time through the gate input that arrives last (arrival times `arr`). -/
def slowPath (C : Netlist.Circuit) (arr : ℕ → ℚ) (j : ℕ) : List ℕ := Id.run do
  let mut path := [j]
  let mut cur := j
  for _ in [0:C.gates.length] do
    if cur < C.base then break
    match C.gates[cur - C.base]? with
    | some (_, i :: ins) =>
      cur := ins.foldl (fun b x => if arr b < arr x then x else b) i
      path := cur :: path
    | _ => break
  return path

/-- A slow path in words, with the delay of each gate: `a → n3 (+12) → q (+20)`. -/
def pathText (C : Netlist.Circuit) (arr : ℕ → ℚ) (netName : ℕ → String) (path : List ℕ) :
    String :=
  " → ".intercalate (path.zipIdx.map fun (n, k) =>
    if k = 0 || n < C.base then netName n
    else s!"{netName n} (+{showShort (arr n - arr (path.getD (k - 1) n))})")

/-- Check the timing of `C`, whose gates are those of `gs` in order. -/
def verifyTiming (C : Netlist.Circuit) (gs : List LogicGateLit) (t : TimingLit)
    (netName : ℕ → String) : Except String (VerifiedTiming C) := do
  for (nm, r) in [("period", t.period), ("setup", t.setup), ("clockToQ", t.clockToQ),
      ("inputDelay", t.inputDelay)] do
    checkVector s!"timing: {nm}" #[r] 1
  let delays ← gateDelaysOf gs (·.delay) (t.gateDelays.getD #[]) "delay"
  let src (i : ℕ) : ℚ := if i < C.nIn then t.inputDelay.toRat else t.clockToQ.toRat
  let D : Netlist.Circuit.Timing := ⟨src, fun k => delays.getD k 0⟩
  -- Arrival times, gate by gate.
  let mut a : Array ℚ := (Array.range C.base).map src
  for g in C.gates, k in [0:C.gates.length] do
    let m := g.2.foldl (fun acc j => max acc (a.getD j 0)) (a.getD (g.2.headD 0) 0)
    a := a.push (m + D.delay k)
  let arr (i : ℕ) : ℚ := a.getD i 0
  let period := t.period.toRat
  let setup := t.setup.toRat
  let worst := C.ffD.foldl (fun acc j => max acc (arr j)) 0
  let slowest := C.ffD.foldl (fun b j => if arr b < arr j then j else b) (C.ffD.headD 0)
  unless C.ffD.isEmpty || decide (arr slowest + setup ≤ period) do
    throw s!"timing: the clock is too fast. The slowest path reaches the flip-flop input \
      {netName slowest} {showShort (arr slowest)} after the clock edge; with the set-up time \
      {showShort setup}, the clock period must be at least {showShort (arr slowest + setup)} \
      (now {showShort period}). Fix: that clock period, or make this path \
      {showShort (arr slowest + setup - period)} faster: \
      {pathText C arr netName (slowPath C arr slowest)}"
  let required := t.outputRequired.map (·.toRat)
  if let some q := required then
    let late := C.outs.foldl (fun b j => if arr b < arr j then j else b) (C.outs.headD 0)
    unless C.outs.isEmpty || decide (arr late ≤ q) do
      throw s!"timing: the output {netName late} settles at {showShort (arr late)}, later than \
        required, {showShort q}. Fix: make this path {showShort (arr late - q)} faster, or \
        require {showShort (arr late)}: {pathText C arr netName (slowPath C arr late)}"
  if h : C.arrivalOk D arr = true ∧ C.ffD.all (fun j => decide (arr j + setup ≤ period)) = true
  then
    if ho : ∀ q, required = some q → C.outs.all (fun j => decide (arr j ≤ q)) = true then
      let hc ← match t.hold with
        | some hd => some <$> verifyHold C gs t hd netName
        | none => pure none
      pure ⟨D, arr, period, setup, required, worst, h.1, h.2, ho, hc⟩
    else throw "timing: the output check failed"
  else throw "timing: the check failed"

/-- The gate type named `s`. -/
def logicOp? : String → Option Netlist.Op
  | "and" => some .and | "or" => some .or | "nand" => some .nand | "nor" => some .nor
  | "xor" => some .xor | "xnor" => some .xnor | "not" => some .not | "buf" => some .buf
  | "mux" => some .mux | "zero" => some .zero | "one" => some .one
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

/-- A netlist read from its parts, numbered: the circuit, the name of each net, and the gates in
the order the circuit uses (as indices into `gates`). It refuses two drivers on a net, a
floating input, a wrong number of inputs on a gate, and a loop with no flip-flop. -/
def readNetlist (inputs outputs : Array String) (gates : Array LogicGateLit)
    (ffs : Array FlipFlopLit) :
    Except String (Netlist.Circuit × Array String × Array ℕ) := do
  -- Drivers: the inputs, the flip-flops and the gates.
  let drivers : Array (String × String) :=
    inputs.map (fun s => (s, s!"input {s}")) ++ ffs.map (fun f => (f.q, f.id)) ++
      gates.map fun g => (g.output, g.id)
  let mut driverOf : Std.HashMap String String := {}
  for d in drivers do
    if let some e := driverOf[d.1]? then
      throw s!"net {d.1} is driven by two outputs, {e} and {d.2}: they are shorted \
        together"
    driverOf := driverOf.insert d.1 d.2
  for g in gates do
    let some op := logicOp? g.type
      | throw s!"gate {g.id}: type must be and, or, nand, nor, xor, xnor, not, buf, mux, zero \
          or one, not \"{g.type}\""
    if op = .not || op = .buf then
      unless g.inputs.size = 1 do throw s!"gate {g.id}: a {g.type} gate has one input"
    else if op = .mux then
      unless g.inputs.size = 3 do
        throw s!"gate {g.id}: a mux has three inputs, [a, b, select] (b when select is 1)"
    else if op = .zero || op = .one then
      unless g.inputs.size = 0 do throw s!"gate {g.id}: a constant {g.type} has no input"
    else
      unless 2 ≤ g.inputs.size do throw s!"gate {g.id}: a {g.type} gate has two inputs or more"
  let undriven (what net : String) : Except String Unit := do
    unless driverOf.contains net do
      throw s!"{what} reads the net {net}, which nothing drives (a floating input)"
  for g in gates do
    for s in g.inputs do undriven s!"gate {g.id}" s
  for f in ffs do undriven s!"flip-flop {f.id}" f.d
  for s in outputs do undriven s!"output {s}" s
  -- Order the gates by depth (inputs and flip-flop outputs have depth 0; a gate is one deeper
  -- than its deepest driving gate), and in their listed order at the same depth. Each gate then
  -- reads only inputs, flip-flop outputs and gates placed before it. One pass (Kahn's method).
  let mut gateOf : Std.HashMap String ℕ := {}
  for g in gates, k in [0:gates.size] do gateOf := gateOf.insert g.output k
  let mut readers : Array (Array ℕ) := Array.replicate gates.size #[]
  let mut waiting : Array ℕ := Array.replicate gates.size 0
  for g in gates, k in [0:gates.size] do
    for s in g.inputs do
      if let some d := gateOf[s]? then
        readers := readers.modify d (·.push k)
        waiting := waiting.modify k (· + 1)
  let mut depth : Array ℕ := Array.replicate gates.size 1
  let mut queue : Array ℕ := (Array.range gates.size).filter (waiting[·]! = 0)
  let mut head := 0
  while h : head < queue.size do
    let k := queue[head]
    head := head + 1
    for r in readers[k]! do
      depth := depth.modify r (max · (depth[k]! + 1))
      waiting := waiting.modify r (· - 1)
      if waiting[r]! = 0 then queue := queue.push r
  if queue.size < gates.size then
    let names := ((Array.range gates.size).filter (waiting[·]! ≠ 0)).toList.map (gates[·]!.id)
    throw s!"combinational loop: the gates {", ".intercalate names} read each other's \
      outputs with no flip-flop in between"
  let order := (Array.range gates.size).qsort fun a b =>
    depth[a]! < depth[b]! || (depth[a]! = depth[b]! && a < b)
  let mut known : Array String := inputs ++ ffs.map (·.q)
  let mut num : Std.HashMap String ℕ := {}
  for s in known, i in [0:known.size] do num := num.insert s i
  for k in order do
    num := num.insert gates[k]!.output known.size
    known := known.push gates[k]!.output
  let idx (s : String) : ℕ := num.getD s known.size
  let gs := order.toList.map fun k =>
    let g := gates[k]!
    (((logicOp? g.type).getD .buf), g.inputs.toList.map idx)
  let C : Netlist.Circuit :=
    { nIn := inputs.size, nFF := ffs.size, gates := gs,
      ffD := ffs.toList.map (idx ·.d), outs := outputs.toList.map idx }
  pure (C, known, order)

/-- Names joined as in a sentence: `x`, `x and y`, `x, y and z`. -/
def sentenceList : List String → String
  | [] => ""
  | [x] => x
  | xs => s!"{", ".intercalate xs.dropLast} and {xs.getLast!}"

/-- A net name split as a bit of a word: `a[3]` is bit 3 of `a`; other names are themselves. -/
def splitBit (n : String) : String × Option ℕ :=
  match n.splitOn "[" with
  | [base, rest] =>
    if rest.endsWith "]" then
      match (String.ofList rest.toList.dropLast).toNat? with
      | some i => (base, some i)
      | none => (n, none)
    else (n, none)
  | _ => (n, none)

/-- Input values in words, with the bits of a word put together as a number:
`a = 12, b = 5, cin = 1`. -/
def onesText (names : List String) (bits : List Bool) : String :=
  let groups := (names.zip bits).foldl (fun (acc : List (String × ℕ × Bool)) (n, b) =>
    let (base, idx) := splitBit n
    let add := match idx with
      | some i => if b then 2 ^ i else 0
      | none => if b then 1 else 0
    match acc.findIdx? (·.1 == base) with
    | some k => acc.modify k fun (g, v, w) => (g, v + add, w || idx.isSome)
    | none => acc ++ [(base, add, idx.isSome)]) []
  if groups.isEmpty then "no inputs"
  else ", ".intercalate (groups.map fun (g, v, _) => s!"{g} = {v}")

/-- Validate a raw `logic-schematic` certificate. -/
def verifyLogicSchematic (c : LogicSchematicLit) : Except String VerifiedLogicSchematic := do
  unless c.kind = "logic-schematic" do
    throw s!"kind: expected \"logic-schematic\", got \"{c.kind}\""
  let ffs := c.flipFlops.getD #[]
  let (C, known, order) ← readNetlist c.inputs c.outputs c.gates ffs
  -- Fan-out, with messages.
  if let some m := c.maxFanout then
    for i in [0:C.size] do
      unless decide (C.fanout i ≤ m) do
        throw s!"net {known[i]!} feeds {C.fanout i} gate inputs, more than the fan-out limit \
          of {m}"
  -- Truth table, with messages.
  let rows ← (c.table.getD #[]).toList.mapM fun r => do
    let what := s!"table row {r.inputs}/{r.state.getD ""}"
    pure ({ x := ← bitsOf what r.inputs c.inputs.size, st := ← bitsOf what (r.state.getD "") C.nFF,
            out := ← bitsOf what r.outputs c.outputs.size,
            next := ← bitsOf what (r.next.getD "") C.nFF } : Netlist.Circuit.Row)
  for r in rows do
    unless C.rowOk r do
      let a := C.fill r.x r.st
      let bit (b : Bool) := if b then "1" else "0"
      let ffNames := (c.flipFlops.getD #[]).toList.map (·.q)
      let given := onesText c.inputs.toList r.x ++
        (if ffNames.isEmpty then "" else s!", and the state {onesText ffNames r.st}")
      let wrong (names : List String) (got want : List Bool) (what : String) :=
        (names.zip (got.zip want)).filterMap fun (n, g, w) =>
          if g != w then some s!"{what} {n} is {bit g} but the table says {bit w}" else none
      let bad := wrong c.outputs.toList (C.outs.map (a.getD · false)) r.out "output" ++
        wrong ffNames (C.ffD.map (a.getD · false)) r.next "the next value of"
      throw s!"the schematic does not match its truth table: with {given}, \
        {", ".intercalate bad}"
  let timing ← match c.timing with
    | some t => some <$> verifyTiming C (order.toList.map (c.gates[·]!)) t (known.getD · "?")
    | none => pure none
  if h : C.orderedB = true ∧ C.tableOk rows = true then
    if hf : ∀ m, c.maxFanout = some m → C.fanoutOk m = true then
      pure ⟨C, c.maxFanout, rows, h.1, hf, h.2, C.completeB rows, id, timing⟩
    else throw "the fan-out check failed"
  else
    throw "the check failed"

/-- Parse a JSON string and `verifyLogicSchematic` it. -/
def verifyLogicSchematicJson (s : String) : Except String VerifiedLogicSchematic := do
  let j ← Json.parse s
  let c ← fromJson? (α := LogicSchematicLit) j
  verifyLogicSchematic c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ElectronicsNetlist

open Englib.Run Englib.Cert

/-- Checks `logic-schematic` certificates. -/
def checkLogicSchematic : KindCheck := .custom fun kind contents report => do
  match verifyLogicSchematicJson contents with
  | .ok V =>
    let tableNote := if V.complete then "the table lists every input and state, so \
        the schematic does exactly what it says"
      else "the table rows checked are those given; the table does not list every input"
    let timingNote := match V.timing with
      | some t => match t.holdCheck with
        | some _ => "clock skew and glitches are not checked; the gate delays come from \
            the data sheets"
        | none => "hold times are not checked (no shortest delays given); clock skew and \
            glitches are not checked; the gate delays come from the data sheets"
      | none => "timing is not checked (no timing data)"
    let evidence := ["the gates and nets were read correctly from the schematic (the \
        extraction step)", timingNote, "voltage levels and loading are not checked",
      tableNote]
    let fan := match V.maxFanout with
      | some m => s!"fan-out at most {m}"
      | none => "fan-out not checked"
    let tim := match V.timing with
      | some t => s!", latest flip-flop input at {showDec t.worst 3} for a period of " ++
          s!"{showDec t.period 3} and set-up {showDec t.setup 3}" ++
          (match t.holdCheck with
            | some hd => s!", earliest change at {showDec hd.first 3} for a hold of " ++
                s!"{showDec hd.hold 3}"
            | none => "")
      | none => ""
    report true [("kind", kind), ("verdict", "driven-loop-free-table-holds"),
      ("rows", toJson V.rows.length), ("complete", toJson V.complete),
      ("evidenceNeeded", toJson evidence)]
      (s!"  ({V.C.gates.length} gates, {V.C.nFF} flip-flops: one driver per net, no " ++
        s!"loop without a flip-flop, {fan}, {V.rows.length} table rows hold" ++
        s!"{if V.complete then " (complete)" else ""}{tim}; " ++
        s!"evidence still needed: {evidence})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "logic-schematic", check := checkLogicSchematic }]

end Englib.Cert.Kinds.ElectronicsNetlist
