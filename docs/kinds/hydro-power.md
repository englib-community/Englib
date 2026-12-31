# Hydro power certificates

| `kind` | Claim |
|---|---|
| `"hydro-power"` | a small hydro plant gives at least a power at a flow, and so at its best flow |

A `hydro-power` certificate claims that a small hydro plant gives at least a given power at a flow
(`Englib.Electrical.Generation.Hydro`): the power is `η ρ g Q (H − k Q²)`, with the pipe losing `k
Q²` of the gross head. The best flow loses a third of the head and gives at least as much. Units:
kg/m³, m/s², m³/s, m, s²/m⁵ for `k`, W.

**What it does not prove**: one efficiency over the flows covered and a pipe loss growing with the
square of the flow; the flow available after the environmental flow is another check.

**Inputs refused**: a negative `density` or `gravity`; `efficiency` outside 0 to 1 (write 90% as
`0.9`).

Schema: [`schemas/hydro-power.schema.json`](../../schemas/hydro-power.schema.json);
authoritative definitions: `Englib/Electrical/Generation/Hydro.lean`,
`Englib/Cert/Electrical/HydroPower.lean`.

<!-- validity -->
**Range of validity** (`hydro-power`). The numbers `efficiency`, `lossCoefficient`, `flow`, `grossHead` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
