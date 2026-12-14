# Laplace pressure certificates

| `kind` | Claim |
|---|---|
| `"laplace-pressure"` | the pressure inside a droplet or bubble exceeds the outside by at most a value, and so for any larger one |

A `laplace-pressure` certificate claims that the pressure inside a droplet or bubble exceeds the
outside by at most a value, and so for any larger one (`Englib.Nanotechnology.Laplace`): `2 γ / r`.
Units: N/m, m, Pa.

**What it does not prove**: a sphere with a constant surface tension, which itself changes at a few
nanometres.

Schema: [`schemas/laplace-pressure.schema.json`](../../schemas/laplace-pressure.schema.json);
authoritative definitions: `Englib/Nanotechnology/Laplace.lean`,
`Englib/Cert/Nanotechnology/LaplacePressure.lean`.
