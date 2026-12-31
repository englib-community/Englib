# Urban air box model certificates

| `kind` | Claim |
|---|---|
| `"box-model"` | the air over a city stays at most at a concentration, and so with any deeper mixed layer |

A `box-model` certificate claims that the air over a city stays at most at a concentration, and so
with any deeper mixed layer (`Englib.Environmental.BoxModel`): `Cb + q L / (u H)`. Units: g/m³,
g/(m²·s), m, m/s.

**What it does not prove**: one well-mixed box; concentrations near sources are much higher, and the
limit comes from the standard that applies.

**Inputs refused**: a negative `background`.

Schema: [`schemas/box-model.schema.json`](../../schemas/box-model.schema.json);
authoritative definitions: `Englib/Environmental/BoxModel.lean`,
`Englib/Cert/Environmental/BoxModel.lean`.

<!-- validity -->
**Range of validity** (`box-model`). The numbers `wind`, `mixingHeight` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
