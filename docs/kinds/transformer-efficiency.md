# Transformer efficiency certificates

| `kind` | Claim |
|---|---|
| `"transformer-efficiency"` | a transformer is at least a given efficiency at a load, and so at its best load |

A `transformer-efficiency` certificate claims that a transformer is at least a given efficiency at a
load (`Englib.Electrical.Machines.Transformer`): with the rated power `S`, the iron losses `i` and
the copper losses `c` at full load, the efficiency at the load share `x` is `S x / (S x + i + c
x²)`, and it is highest where the copper losses equal the iron losses. Units: kW for the power and
the losses; the load share has none.

**What it does not prove**: unity power factor and losses from the standard tests at rated voltage
and temperature; the efficiency asked by a regulation is data from that regulation.

Schema: [`schemas/transformer-efficiency.schema.json`](../../schemas/transformer-efficiency.schema.json);
authoritative definitions: `Englib/Core/Elementary/Sqrt.lean`,
`Englib/Cert/Electrical/TransformerEfficiency.lean`.

<!-- validity -->
**Range of validity** (`transformer-efficiency`). The numbers `ironLoss`, `copperLoss`, `load` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
