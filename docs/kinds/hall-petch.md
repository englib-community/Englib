# Hall–Petch yield strength certificates

| `kind` | Claim |
|---|---|
| `"hall-petch"` | a metal with a grain size yields at least at a stress, and so does any finer-grained one |

A `hall-petch` certificate claims that a metal with a grain size yields at least at a stress, and so
does any finer-grained one (`Englib.Materials.GrainSize`, Hall–Petch): `σ = σ₀ + k / √d`, with the
square root bounded exactly. Units: MPa, MPa·√m, m (or MPa·√mm with mm).

**What it does not prove**: Hall–Petch constants fitted for this alloy and temper; the law fails for
nanometre grains.

Schema: [`schemas/hall-petch.schema.json`](../../schemas/hall-petch.schema.json);
authoritative definitions: `Englib/Core/Elementary/Sqrt.lean`,
`Englib/Cert/Materials/HallPetch.lean`.

<!-- validity -->
**Range of validity** (`hall-petch`). The numbers `friction`, `coefficient`, `grain` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
