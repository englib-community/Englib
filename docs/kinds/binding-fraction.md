# Binding fraction certificates

| `kind` | Claim |
|---|---|
| `"binding-fraction"` | at least a share of the sites of an affinity biosensor is bound at a concentration, and at every higher one |

A `binding-fraction` certificate claims that at least a given share of the sites of an affinity
biosensor (or receptor) is bound at a concentration, and at every higher one
(`Englib.IndustrialBiotech.Biosensor`, Langmuir): the share is `c / (K_D + c)`, below 1. Units: one
concentration unit for `K_D` and `c`; the share is a fraction.

**What it does not prove**: Langmuir binding at equilibrium, with one kind of site and the
concentration at the surface equal to the bulk one. The time to reach equilibrium is another check.

Schema: [`schemas/binding-fraction.schema.json`](../../schemas/binding-fraction.schema.json);
authoritative definitions: `Englib/IndustrialBiotech/Biosensor.lean`,
`Englib/Cert/IndustrialBiotech/Binding.lean`.

<!-- validity -->
**Range of validity** (`binding-fraction`). The numbers `kd`, `concentration` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
