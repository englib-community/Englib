# Crystallite size certificates

| `kind` | Claim |
|---|---|
| `"crystal-size"` | the crystallites of a sample are at most a size, from the width of an X-ray peak, and so are those giving any broader peak |

A `crystal-size` certificate claims that the crystallites of a powder or a film are at most a given
size, from the width of an X-ray peak, and so is any sample with a broader peak
(`Englib.Nanotechnology.Scherrer`): the size is `K λ / (β cos θ)`. The cosine of the angle is an
input. Units: nm for the wavelength and the size; radians for the width `β`.

**What it does not prove**: the Scherrer relation, a mean size of coherent domains valid below about
100 nm, with the instrument broadening removed from the width; strain broadening is not separated.

**Inputs refused**: `cosTheta` outside 0 to 1 (write 90% as `0.9`).

Schema: [`schemas/crystal-size.schema.json`](../../schemas/crystal-size.schema.json);
authoritative definitions: `Englib/Nanotechnology/Scherrer.lean`,
`Englib/Cert/Nanotechnology/CrystalSize.lean`.

<!-- validity -->
**Range of validity** (`crystal-size`). The numbers `shapeFactor` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
