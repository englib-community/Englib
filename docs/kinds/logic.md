# Logic certificates

| `kind` | Claim |
|---|---|
| `"logic"` | two circuits of NAND gates give the same outputs |

A certificate of kind `logic` gives
`inputs` (how many), and two circuits `left` and `right`, each with `gates` (the two wires each NAND
gate reads) and `outputs` (wires). Wires are numbered: first the inputs, then one per gate.
Schema: [`schemas/logic.schema.json`](../../schemas/logic.schema.json); definitions:
`Englib/Electronics/Logic.lean`, `Englib/Cert/Electronics/Logic.lean`.

**What it proves**: two circuits of NAND gates give the same outputs.
