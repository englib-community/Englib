# Silo pressure certificates

| `kind` | Claim |
|---|---|
| `"silo-pressure"` | the pressure of a stored material in a silo stays at most a given value down to a depth |

In Janssen's model the walls carry part of the weight, and the pressure at the depth `z` is
`(w / k) (1 − e^(−k z))` for every pressure that obeys the balance of a slice
(`Englib.OtherEngineering.Silo.IsFilled.eq`); it never exceeds `w / k`. The checker bounds the
exponential exactly; the theorem covers every depth down to the one given.

**What it does not prove**: the coefficient `k` (from the wall friction, the ratio of horizontal to vertical pressure and
the radius) is an input; filling only: pressures during discharge are higher and the code that
applies gives the factors to use.

Schema: [`schemas/silo-pressure.schema.json`](../../schemas/silo-pressure.schema.json);
authoritative definitions: `Englib/OtherEngineering/Silo.lean`,
`Englib/Cert/OtherEngineering/Silo.lean`.

<!-- validity -->
**Range of validity** (`silo-pressure`). The numbers `friction`, `depth` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
