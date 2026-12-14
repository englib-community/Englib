# Carbon capture intensity certificates

| `kind` | Claim |
|---|---|
| `"capture-intensity"` | a power plant with carbon capture emits at most a mass of CO₂ per useful MWh, and so with any larger captured share |

A `capture-intensity` certificate claims that a power plant with carbon capture emits at most a
given mass of CO₂ per useful MWh, and so with any larger captured share
(`Englib.Chemical.CarbonCapture`): capturing a share `c` costs a share `p` of the output, so the
intensity is `e (1 − c) / (1 − p)`. Units: t CO₂ per MWh for `e` and the claim; the shares are
fractions.

**What it does not prove**: stack emissions only: the fuel chain and leaks from storage are not
counted. The captured share and the output penalty are taken at the same load.

Schema: [`schemas/capture-intensity.schema.json`](../../schemas/capture-intensity.schema.json);
authoritative definitions: `Englib/Chemical/CarbonCapture.lean`,
`Englib/Cert/Chemical/CaptureIntensity.lean`.
