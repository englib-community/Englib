# Flash certificates

| `kind` | Claim |
|---|---|
| `"flash"` | the share of vapour of a mixture lies in a bracket |

A `flash` certificate gives the fractions `z` of a feed, the equilibrium numbers `k`, and a bracket
`lo`, `hi` of the share of vapour. Schema: [`schemas/flash.schema.json`](../../schemas/flash.schema.json);
definitions: `Englib/Chemical/Flash.lean`, `Englib/Cert/Chemical/Flash.lean`.

**What it proves**: a split into vapour and liquid exists, and every split lies in the bracket.

<!-- validity -->
**Range of validity** (`flash`). The numbers `k` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. The block must also state the conditions `temperature` (`conditions`: where they were measured). See [what each kind validates](../validation.md).
<!-- /validity -->
