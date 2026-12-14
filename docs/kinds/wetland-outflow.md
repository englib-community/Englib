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
