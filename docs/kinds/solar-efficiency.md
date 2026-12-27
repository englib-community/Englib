# Solar cell efficiency certificates

| `kind` | Claim |
|---|---|
| `"solar-efficiency"` | a solar cell converts at least a share of the light, with a fill factor at most 1 |

A `solar-efficiency` certificate claims that a solar cell converts at least a share of the light
(`Englib.Electronics.SolarCell`): the efficiency is `Pmax / (G A)`, equal to the fill factor times
`Voc Isc / (G A)`, with a fill factor at most 1. Units: W, V, A, W/m², m².

**What it does not prove**: measured under the test conditions stated (irradiance, spectrum,
temperature), with the area defined as in the test report.

**Inputs refused**: data that give an efficiency below 0 or above 1 (often a wrong unit).

Schema: [`schemas/solar-efficiency.schema.json`](../../schemas/solar-efficiency.schema.json);
authoritative definitions: `Englib/Electronics/SolarCell.lean`,
`Englib/Cert/Electronics/SolarEfficiency.lean`.
