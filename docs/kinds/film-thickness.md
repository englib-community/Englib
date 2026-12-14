# Deposited film thickness certificates

| `kind` | Claim |
|---|---|
| `"film-thickness"` | a film grown at a rate for a time has a thickness in a range |

A `film-thickness` certificate claims that a film grown at a rate for a time has a thickness in a
range (`Englib.Nanotechnology.Deposition`): `g t`. Units: nm/s, s, nm.

**What it does not prove**: a constant rate; nucleation delay, drift and uniformity are measured
separately.

Schema: [`schemas/film-thickness.schema.json`](../../schemas/film-thickness.schema.json);
authoritative definitions: `Englib/Nanotechnology/Deposition.lean`,
`Englib/Cert/Nanotechnology/FilmThickness.lean`.
