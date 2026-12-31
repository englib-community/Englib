# Chemostat biomass certificates

| `kind` | Claim |
|---|---|
| `"chemostat-biomass"` | a continuous culture keeps at least a biomass at steady state instead of washing out |

A `chemostat-biomass` certificate claims that a continuous culture (a chemostat, an activated sludge
tank without recycle) keeps at least a given biomass at steady state instead of washing out
(`Englib.EnvironmentalBiotech.Chemostat`, Monod kinetics): the substrate settles at `S* = K_s D /
(μ_max − D)` and the biomass at `X* = Y (S_in − S*)`. Units: 1/h for `μ_max` and `D`; one
concentration unit for `K_s`, `S_in` and the biomass.

**What it does not prove**: a well-mixed tank with Monod kinetics and a constant yield; whether the
steady state is reached and stable, and maintenance and death of the cells, are other checks.

Schema: [`schemas/chemostat-biomass.schema.json`](../../schemas/chemostat-biomass.schema.json);
authoritative definitions: `Englib/EnvironmentalBiotech/Chemostat.lean`,
`Englib/Cert/EnvironmentalBiotech/ChemostatBiomass.lean`.

<!-- validity -->
**Range of validity** (`chemostat-biomass`). The numbers `muMax`, `halfSaturation`, `yield`, `dilution` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
