# Wood shrinkage certificates

| `kind` | Claim |
|---|---|
| `"wood-shrinkage"` | a piece of wood drying from one moisture content to another shrinks at most by an amount, and so with any less drying |

A `wood-shrinkage` certificate claims that a piece of wood drying from one moisture content to
another shrinks at most by a given amount, and so with any less drying
(`Englib.Materials.WoodMoisture`): wood shrinks only below the fibre saturation point `f`, in
proportion, by `D s (min(m, f) − min(m', f)) / f`. Units: one length unit for the size and the
shrinkage; moisture contents and the total shrinkage are fractions.

**What it does not prove**: shrinkage in proportion to the moisture content below the fibre
saturation point, with the total shrinkage of the species and direction (radial or tangential) as
input; distortion and checking are other checks.

Schema: [`schemas/wood-shrinkage.schema.json`](../../schemas/wood-shrinkage.schema.json);
authoritative definitions: `Englib/Materials/WoodMoisture.lean`,
`Englib/Cert/Materials/WoodShrinkage.lean`.

<!-- validity -->
**Range of validity** (`wood-shrinkage`). The numbers `totalShrinkage`, `fibreSaturation` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
