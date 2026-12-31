# Treatment wetland certificates

| `kind` | Claim |
|---|---|
| `"wetland-outflow"` | a treatment wetland's outflow stays at most at a concentration, and so for a larger wetland |

A `wetland-outflow` certificate claims that a treatment wetland's outflow stays at most at a
concentration, and so for any larger wetland (`Englib.EnvironmentalBiotech.Wetland`): `C₀ e^(−k A /
Q)`, with the exponential bounded exactly. Units: mg/L, m/day, m², m³/day.

**What it does not prove**: plug flow and first-order removal to zero, with a rate fitted by the
design method used.

Schema: [`schemas/wetland-outflow.schema.json`](../../schemas/wetland-outflow.schema.json);
authoritative definitions: `Englib/Core/Elementary/Exp.lean`,
`Englib/Cert/EnvironmentalBiotech/Wetland.lean`.

<!-- validity -->
**Range of validity** (`wetland-outflow`). The numbers `rate`, `inflow` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
