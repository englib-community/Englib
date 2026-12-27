# Logic-schematic certificates

| `kind` | Claim |
|---|---|
| `"logic-schematic"` | the inputs and the state fix the value of every net of a logic schematic (it cannot oscillate or latch on its own) |

A `logic-schematic` certificate lists the gates and flip-flops of a logic schematic, and the
nets (wires) they read and drive. It is exported from the schematic editor as a netlist; the
checker never sees the drawing. Schema:
[`schemas/logic-schematic.schema.json`](../../schemas/logic-schematic.schema.json); definitions:
`Englib/Electronics/Netlist.lean`, `Englib/Cert/Electronics/Netlist.lean`.

- `inputs`, `outputs`: the input and output nets.
- `gates`: `{id, type, inputs, output}`. `type` is one of:
  - `and`, `or`, `nand`, `nor`, `xor` or `xnor`, with two inputs or more;
  - `not` or `buf`, with one input.
- `flipFlops` (optional): `{id, d, q}`, D flip-flops. Their outputs `q` are the state.
- `maxFanout` (optional): the largest number of inputs one net may feed. Take it from the data
  sheet of the logic family.
- gate types also include `mux` (inputs `[a, b, select]`: `b` when `select` is 1) and the
  constants `zero` and `one` (no input).
- `table` (optional): rows `{inputs, state, outputs, next}`, written as strings of `0` and `1`.
  The bits follow the order of `inputs`, `flipFlops` and `outputs`.
- `timing` (optional): times from the data sheets, in one unit, counted from the clock edge:
  - `period`, `setup`;
  - `clockToQ` and `inputDelay`: when flip-flop outputs and inputs have settled, at the latest;
  - `gateDelays`: `{type, delay}`, the longest delay of each gate type (a gate may carry its own
    `delay`);
  - `outputRequired` (optional): when the outputs must have settled;
  - for the hold check (optional): `hold`, `clockToQMin`, `inputDelayMin` and `gateMinDelays`
    (the shortest delays; a gate may carry its own `minDelay`).

**What the checker tests**:
- every net has **exactly one driver** (an input, a flip-flop or a gate). Two drivers mean two
  outputs shorted together; no driver means a floating input;
- **no combinational loop**: the gates can be put in an order where each one reads only inputs,
  flip-flop outputs and gates placed before it. A loop with no flip-flop is refused, naming
  the gates in it. An SR latch made of two cross-coupled gates is such a loop;
- the fan-out of every net is at most `maxFanout`;
- each row of the table: the values on the nets are computed, checked gate by gate, and must
  give the row's outputs and next state. When the rows list every input and state, in counting
  order, the table is **complete**;
- with timing data, the latest time each net settles is computed gate by gate (the slowest
  input plus the gate's longest delay). Every flip-flop input must settle `setup` before the
  next clock edge, and every output by `outputRequired`. With hold data, the earliest time
  each net can change is computed the same way with the shortest delays; no flip-flop input
  may change before `hold`.

**What it proves**:
- the inputs and the state fix the value of every net (`determined`). So the circuit cannot
  oscillate or latch on its own;
- every net feeds at most the fan-out limit (`fanout_le`);
- for each row, any values that obey every gate give the row's outputs and next state
  (`table_holds`);
- with a complete table, the schematic does exactly what the table says, for every input and
  state (`complete_holds`);
- with timing data, for any real delays within the data sheet values, every flip-flop input
  has settled before the set-up time (`setup_met`), every output by its required time
  (`outputs_in_time`), and no flip-flop input changes within the hold time (`hold_met`).

**Not checked**:
- that the netlist matches the drawing (the extraction step);
- the delays themselves (they come from the data sheets);
- clock skew (the clock is taken to reach every flip-flop at the same time), glitches and
  metastability;
- voltage levels and loading currents;
- with an incomplete table, the rows it leaves out. The Python helper `logic_truth_table`
  lists every row by default.

The Python producers are:
- `logic_schematic_certificate`;
- `logic_truth_table`: makes the table from a Python function;
- `logic_schematic_from_yosys`: reads the JSON netlist that Yosys writes from Verilog (or from
  VHDL, through the GHDL plugin). It reads:
  - Yosys's gate cells (`$_AND_`, `$_MUX_`, `$_AOI3_`, …);
  - constant bits;
  - flip-flops on one clock, with or without a synchronous reset and an enable. These become a
    plain D flip-flop with a multiplexer in front.

  The clock is left out of the inputs. Refused, with the reason: asynchronous resets, latches,
  several clocks, and undefined bits.

Example from Verilog:
[`logic_schematic_counter4.py`](../../examples/python/logic_schematic_counter4.py). It is a 4-bit
counter with reset and enable, made into gates by Yosys. All 256 rows of its state table are
checked against a spec written in Python.

Example: [`logic_schematic_adder.py`](../../examples/python/logic_schematic_adder.py), a full adder
and a 2-bit counter with its timing. The refused versions:
- a wrong carry gate;
- two drivers on one net;
- a floating input;
- an SR latch;
- a fan-out limit that is broken;
- a clock too fast for the longest path;
- a hold time longer than the shortest path.

**Inputs refused**: a schematic with no gate and no flip-flop; a negative time in `timing`; a type
of gate with two delays.
