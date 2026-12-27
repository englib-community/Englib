# Ground sample distance certificates

| `kind` | Claim |
|---|---|
| `"ground-sample"` | an aerial camera at a height sees the ground with pixels at most a given size, and at any lower height |

A camera with pixel pitch `p` and focal length `f`, at the height `H` above the ground, sees
pixels of `H p / f` on the ground (`Englib.Geomatic.Photogrammetry.gsd`). The check is exact;
the theorem covers every lower height. A refusal gives the highest height allowed
(`Photogrammetry.height`).

**What it does not prove**: a vertical photograph over flat ground at that height; the pixel
size only, not the sharpness (blur, motion, atmosphere) or the accuracy of the map made from
the photographs.

**Inputs refused**: a negative `height`.

Schema: [`schemas/ground-sample.schema.json`](../../schemas/ground-sample.schema.json);
authoritative definitions: `Englib/Geomatic/Photogrammetry.lean`,
`Englib/Cert/Geomatic/GroundSample.lean`.
