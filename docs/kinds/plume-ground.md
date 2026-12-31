# Chimney plume certificates

| `kind` | Claim |
|---|---|
| `"plume-ground"` | the smoke of a chimney gives at most a given concentration on the ground, for an effective height and any taller one |

On the ground under the axis of a plume, with reflection at the ground, a Gaussian plume gives
`C = Q / (π u σy σz) exp(−H² / (2 σz²))` (`Englib.Environmental.Plume.ground`): emission `Q`,
wind `u` at the stack height, spreads `σy` and `σz` at the distance of interest, effective stack
height `H` (the chimney plus the plume rise). The checker bounds `π` and the exponential exactly;
the theorem covers every taller effective height (`Plume.ground_anti`).

**What it does not prove**: flat ground, steady wind, no chemistry; the spreads, which come
from stability classes or a dispersion model; the plume rise; the worst distance (check several,
or the one where the concentration is highest); the limit, which comes from the air quality
regulation that applies and must be cited by whoever writes the certificate.

Schema: [`schemas/plume-ground.schema.json`](../../schemas/plume-ground.schema.json);
authoritative definitions: `Englib/Environmental/Plume.lean`, `Englib/Cert/Environmental/Plume.lean`.

<!-- validity -->
**Range of validity** (`plume-ground`). The numbers `spreadY`, `spreadZ`, `wind`, `height` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
