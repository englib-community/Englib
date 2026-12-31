# Window solar gain certificates

| `kind` | Claim |
|---|---|
| `"solar-gain"` | a window lets in at most a solar gain, and so does any more shaded window |

A `solar-gain` certificate claims that a window lets in at most a solar gain, and so does any more
shaded window (`Englib.Building.SolarGain`): the gain is `f g A I`. Units: m², W/m², W.

**What it does not prove**: instantaneous gain on the window's plane; the cooling load it causes
lags behind it.

**Inputs refused**: a negative `shading`.

Schema: [`schemas/solar-gain.schema.json`](../../schemas/solar-gain.schema.json);
authoritative definitions: `Englib/Building/SolarGain.lean`,
`Englib/Cert/Building/SolarGain.lean`.

<!-- validity -->
**Range of validity** (`solar-gain`). The numbers `shading`, `transmittance`, `irradiance` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
