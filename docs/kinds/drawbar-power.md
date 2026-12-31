# Drawbar power certificates

| `kind` | Claim |
|---|---|
| `"drawbar-power"` | a tractor engine can sustain a drawbar pull at a speed |

A `drawbar-power` certificate claims that a tractor engine of a power can sustain a drawbar pull at
a speed (`Englib.OtherEngineering.Tractive`): the engine needs `F v / η`, never less than the
drawbar power `F v`. Units: N, m/s, W.

**What it does not prove**: steady pull on level ground with a tractive efficiency that depends on
soil and tyres.

Schema: [`schemas/drawbar-power.schema.json`](../../schemas/drawbar-power.schema.json);
authoritative definitions: `Englib/OtherEngineering/Tractive.lean`,
`Englib/Cert/OtherEngineering/DrawbarPower.lean`.

<!-- validity -->
**Range of validity** (`drawbar-power`). The numbers `efficiency`, `speed` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
