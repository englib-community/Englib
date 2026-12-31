# Casting riser certificates

| `kind` | Claim |
|---|---|
| `"casting-riser"` | a riser freezes after the casting it feeds, with a margin on the moduli |

A `casting-riser` certificate claims that a riser freezes after the casting it feeds, with a margin
(`Englib.Manufacturing.Casting`, Chvorinov's rule): the freezing time is `B M²` with the modulus `M
= V / A` (volume over cooling area), so the riser's modulus must be at least a factor above the
casting's. Units: one length unit (volumes in its cube, areas in its square); the factor has none.

**What it does not prove**: Chvorinov's rule with the same mould constant for casting and riser; the
riser must also hold enough metal and reach the casting, and the factor comes from the foundry
method used.

Schema: [`schemas/casting-riser.schema.json`](../../schemas/casting-riser.schema.json);
authoritative definitions: `Englib/Manufacturing/Casting.lean`,
`Englib/Cert/Manufacturing/CastingRiser.lean`.

<!-- validity -->
**Range of validity** (`casting-riser`). The numbers `factor` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
