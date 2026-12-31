# Packing density certificates

| `kind` | Claim |
|---|---|
| `"packing-density"` | a packed bed of a porosity has a bulk density and a void ratio in ranges |

A `packing-density` certificate claims that a packed bed (grain, soil, powder, filter sand) of
porosity `n` has a bulk density and a void ratio in ranges (`Englib.OtherEngineering.Packing`): the
bulk density is `ρ_s (1 − n)` and the void ratio `n / (1 − n)`. Units: kg/m³ for the densities; the
porosity and void ratio have none.

**What it does not prove**: dry material: water in the pores adds to the bulk density; the porosity
is measured on the packing as placed.

Schema: [`schemas/packing-density.schema.json`](../../schemas/packing-density.schema.json);
authoritative definitions: `Englib/OtherEngineering/Packing.lean`,
`Englib/Cert/OtherEngineering/PackingDensity.lean`.

<!-- validity -->
**Range of validity** (`packing-density`). The numbers `porosity` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
