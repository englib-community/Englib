# Biosorption uptake certificates

| `kind` | Claim |
|---|---|
| `"langmuir-uptake"` | a biosorbent holds at least an uptake at a concentration and above, never more than its capacity |

A `langmuir-uptake` certificate claims that a biosorbent holds at least an uptake at a
concentration, and so at any higher one, never more than its capacity
(`Englib.EnvironmentalBiotech.Langmuir`): `qₘ b C / (1 + b C)`. Units: mg/g, L/mg, mg/L.

**What it does not prove**: equilibrium on one kind of site with constants fitted to tests on this
sorbent and solution.

Schema: [`schemas/langmuir-uptake.schema.json`](../../schemas/langmuir-uptake.schema.json);
authoritative definitions: `Englib/EnvironmentalBiotech/Langmuir.lean`,
`Englib/Cert/EnvironmentalBiotech/Langmuir.lean`.

<!-- validity -->
**Range of validity** (`langmuir-uptake`). The numbers `capacity`, `affinity`, `concentration` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
