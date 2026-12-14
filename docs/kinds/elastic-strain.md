# Elastic strain certificates

| `kind` | Claim |
|---|---|
| `"elastic-strain"` | a linear elastic material under three principal stresses strains at most a value in each direction, and stores no negative energy |

An `elastic-strain` certificate claims that a linear elastic material under three principal stresses
strains at most a value in each direction, and stores no negative energy
(`Englib.Materials.Elasticity`, Hooke's law): `ε₁ = (σ₁ − ν (σ₂ + σ₃)) / E`. Units: one stress unit
for `E` and the stresses; strains have none.

**What it does not prove**: a linear, isotropic, elastic material; yield, creep and anisotropy are
other checks.

Schema: [`schemas/elastic-strain.schema.json`](../../schemas/elastic-strain.schema.json);
authoritative definitions: `Englib/Materials/Elasticity.lean`,
`Englib/Cert/Materials/ElasticStrain.lean`.
