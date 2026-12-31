# Stretchable conductor certificates

| `kind` | Claim |
|---|---|
| `"stretch-resistance"` | a stretchable conductor keeps its resistance at most a limit for every stretch up to a ratio |

A `stretch-resistance` certificate claims that a stretchable conductor (a printed trace on a
wearable) keeps its resistance at most a limit when stretched up to `s` times its length, at
constant volume (`Englib.Materials.Stretchable`): the resistance grows to `R₀ s²`. Units: ohm; the
stretch ratio has none.

**What it does not prove**: constant volume and resistivity; cracks and the percolation of real inks
raise the resistance further, and fatigue under repeated stretching is another check.

Schema: [`schemas/stretch-resistance.schema.json`](../../schemas/stretch-resistance.schema.json);
authoritative definitions: `Englib/Materials/Stretchable.lean`,
`Englib/Cert/Materials/StretchResistance.lean`.

<!-- validity -->
**Range of validity** (`stretch-resistance`). The numbers `stretch` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
