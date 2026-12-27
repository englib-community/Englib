# Additive build time certificates

| `kind` | Claim |
|---|---|
| `"build-time"` | printing a part layer by layer takes at most a time, and the layers cover the part |

A `build-time` certificate claims that printing a part layer by layer takes at most a time
(`Englib.Manufacturing.Additive`): the part needs `⌈h / t⌉` layers of thickness `t`, each taking a
time `τ`, and these layers cover the height. Units: mm for heights, one time unit for `τ` and the
claim.

**What it does not prove**: one time per layer; supports, cooling and post-processing are not
counted.

**Inputs refused**: a negative `height` or `timePerLayer`.

Schema: [`schemas/build-time.schema.json`](../../schemas/build-time.schema.json);
authoritative definitions: `Englib/Manufacturing/Additive.lean`,
`Englib/Cert/Manufacturing/BuildTime.lean`.
