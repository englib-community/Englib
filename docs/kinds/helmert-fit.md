# Helmert transformation certificates

| `kind` | Claim |
|---|---|
| `"helmert-fit"` | a plane Helmert transformation maps every control point within a tolerance of its known coordinates |

The plane Helmert (similarity) transformation is `(x, y) ↦ (p x − q y + tx, q x + p y + ty)`: a
rotation, a scale `√(p² + q²)` and a shift (`Englib.Geomatic.Helmert`). The certificate gives the
four parameters, the control points in both systems and a tolerance; the check compares squared
distances, so it is exact. A refusal names the points that land too far.

**What it does not prove**: how the parameters were fitted (least squares or other); the
systems are related by a similarity, without distortion; the known coordinates are taken as
exact. Points between the control points are not checked.

Schema: [`schemas/helmert-fit.schema.json`](../../schemas/helmert-fit.schema.json);
authoritative definitions: `Englib/Geomatic/Helmert.lean`, `Englib/Cert/Geomatic/Helmert.lean`.
