# Logic-property certificates

| `kind` | Claim |
|---|---|
| `"logic-property"` | some signals of a circuit with flip-flops are 1 at every clock step after reset, for every input sequence |

A `logic-property` certificate says that some signals of a circuit with flip-flops are 1 at
every clock step after reset, for every input sequence. These are the *assertions* of a
hardware design: a value stays in its range, a rule holds, two outputs are never on together.
It can also show *covers*: events that can happen.

```json
{ "kind": "logic-property",
  "netlist": {"inputs": ["occlusion"], "outputs": ["count[0]", "…"], "gates": ["…"],
              "flipFlops": [{"id": "r0", "d": "n5", "q": "count[0]", "init": 0}, "…"]},
  "properties": ["at_most_9"],
  "depth": 1, "proof": "…LRAT…", "stepProof": "…LRAT…",
  "covers": [{"net": "at_9", "steps": ["1", "1", "1", "1", "1", "1", "1", "1", "1", "1"]}] }
```

- `netlist`: as in `logic-schematic`; every flip-flop needs `init`, its value after reset.
- `properties`: the nets that must always be 1. `depth`, `proof`, `stepProof`: the proof by
  k-induction. The base proof shows that the properties hold in the first `depth` clock steps
  after reset; the step proof shows that if they hold for `depth` steps in a row, they hold at
  the next one. Both are LRAT proofs from a SAT solver, checked by Lean's verified checker.
- `invariant` (optional): clauses of `{"net", "value"}` that are true in every state reached
  after reset. They help the step when unreached states would break it. They are proved too.
- `covers` (optional): for each, a net and the inputs at each clock step after reset (strings
  of `0` and `1`, in the order of `inputs`). The checker runs the circuit on those inputs and
  checks that the net is 1 at the last step.

**How it is proved.** A property net is always 1 when the circuit, with the property nets as
its outputs, behaves like a circuit whose outputs are always 1. That is the equivalence after
reset of `logic-equivalence` (`Netlist.prop_holds`).

**When it fails**, the checker gives the shortest input sequence it finds that breaks a
property, for example: `property at_most_9 is false: it is 0 at clock step 11 after reset.
Inputs used: steps 1 to 10: occlusion = 1; step 11: occlusion = 0`.

The Python producer is `logic_property_certificate(netlist, properties, covers=...)`; it finds
the proofs and the cover inputs with a SAT solver. Example:
`examples/python/logic_property_alarm_counter.py`.

**Limits.** One clock, and a reset state for every flip-flop. Timing and voltages are not
checked. When k-induction does not close, an invariant is needed.

**Inputs refused**: no property and no cover, so nothing to prove.
