# Levelling curvature correction certificates

| `kind` | Claim |
|---|---|
| `"curvature-correction"` | the curvature and refraction correction of a level sight is at most a value, and so for any shorter sight |

A `curvature-correction` certificate claims that the curvature and refraction correction of a level
sight is at most a value, and so for any shorter sight (`Englib.Geomatic.Curvature`): `(1 − k) d² /
(2 R)`. Units: m.

**What it does not prove**: a spherical Earth and small angles; the refraction coefficient is an
input that changes with the weather.

Schema: [`schemas/curvature-correction.schema.json`](../../schemas/curvature-correction.schema.json);
authoritative definitions: `Englib/Geomatic/Curvature.lean`,
`Englib/Cert/Geomatic/CurvatureCorrection.lean`.

<!-- validity -->
**Range of validity** (`curvature-correction`). The numbers `refraction` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
