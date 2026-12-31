# Crew duration certificates

| `kind` | Claim |
|---|---|
| `"crew-duration"` | a number of crews finishes a quantity of work within a time, and so do more crews |

A `crew-duration` certificate claims that `n` crews finish a quantity of work within a time, and so
do more crews when the work can be shared (`Englib.Building.Crew`): the duration is `Q / (n p)` for
the productivity `p` of one crew. Units: the work's unit (m², m³, units) for `Q`, work per day for
`p`, days.

**What it does not prove**: work that can be shared without crews getting in each other's way, at
the productivity of one crew measured on similar work; the critical path of the whole project is
another check.

Schema: [`schemas/crew-duration.schema.json`](../../schemas/crew-duration.schema.json);
authoritative definitions: `Englib/Building/Crew.lean`,
`Englib/Cert/Building/CrewDuration.lean`.

<!-- validity -->
**Range of validity** (`crew-duration`). The numbers `productivity` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
