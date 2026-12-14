# Sterile insect release certificates

| `kind` | Claim |
|---|---|
| `"sterile-release"` | releasing sterile males keeps the share of fertile matings at most a value, and so with a larger release |

A `sterile-release` certificate claims that releasing sterile males keeps the share of fertile
matings at most a value, and so with any larger release
(`Englib.EnvironmentalBiotech.SterileInsect`): `W / (W + S)`. Units: insects per area (any
consistent count).

**What it does not prove**: equal competitiveness and full mixing; the share needed comes from the
programme's own studies.

Schema: [`schemas/sterile-release.schema.json`](../../schemas/sterile-release.schema.json);
authoritative definitions: `Englib/EnvironmentalBiotech/SterileInsect.lean`,
`Englib/Cert/EnvironmentalBiotech/SterileInsect.lean`.
