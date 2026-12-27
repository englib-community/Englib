# Light at depth certificates

| `kind` | Claim |
|---|---|
| `"light-depth"` | enough light reaches a depth in a pond, a lake or a photobioreactor, and every shallower depth |

Light falls with depth as `I₀ e^(−k z)` (Beer–Lambert; `Englib.EnvironmentalBiotech.LightDepth`),
so it is at least `Ic` exactly down to `ln(I₀ / Ic) / k` (`LightDepth.enough_iff`). The checker
bounds the exponential exactly; the theorem covers every shallower depth.

**What it does not prove**: one attenuation coefficient for the whole depth (algae themselves shade the water as they
grow); the surface light as given (clouds, season, reflection at the surface).

**Inputs refused**: a negative `depth`.

Schema: [`schemas/light-depth.schema.json`](../../schemas/light-depth.schema.json);
authoritative definitions: `Englib/EnvironmentalBiotech/LightDepth.lean`,
`Englib/Cert/EnvironmentalBiotech/LightDepth.lean`.
