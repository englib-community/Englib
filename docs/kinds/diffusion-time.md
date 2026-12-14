# Molecular message time certificates

| `kind` | Claim |
|---|---|
| `"diffusion-time"` | molecules sent as a message cover a distance within a time, and so every shorter distance |

A `diffusion-time` certificate claims that molecules sent as a message (molecular communication,
signalling in tissue or in a microfluidic chip) cover a distance within a time, and so every shorter
distance (`Englib.Communications.Diffusion`): the typical time is `x² / (2 D)`. Units: SI (m, m²/s,
s), or any consistent set.

**What it does not prove**: free diffusion in one dimension, with no flow, no binding and no decay;
`x² / (2D)` is a typical time, not the time of the first or the last molecule.

Schema: [`schemas/diffusion-time.schema.json`](../../schemas/diffusion-time.schema.json);
authoritative definitions: `Englib/Communications/Diffusion.lean`,
`Englib/Cert/Communications/DiffusionTime.lean`.
