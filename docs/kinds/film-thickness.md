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

<!-- validity -->
**Range of validity** (`film-thickness`). The numbers `rate`, `time` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
