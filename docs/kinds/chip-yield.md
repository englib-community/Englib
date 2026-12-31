# Chip yield certificates

| `kind` | Claim |
|---|---|
| `"chip-yield"` | at least a given share of the dies on a wafer are free of defects, for a die and any smaller one |

With `D` killer defects per area landing at random, a die of area `A` has none with the
probability `e^(−D A)` (`Englib.Nanotechnology.ChipYield`, Poisson model). The checker bounds the
exponential exactly; the theorem covers every smaller die (`ChipYield.yield_anti`).

**What it does not prove**: defects independent and uniform (clustered defects give higher
yields: negative binomial models); killer defects only, not parametric losses or test escapes.

Schema: [`schemas/chip-yield.schema.json`](../../schemas/chip-yield.schema.json);
authoritative definitions: `Englib/Nanotechnology/ChipYield.lean`,
`Englib/Cert/Nanotechnology/ChipYield.lean`.

<!-- validity -->
**Range of validity** (`chip-yield`). The numbers `density` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
