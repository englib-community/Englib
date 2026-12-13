# Flash certificates

| `kind` | Claim |
|---|---|
| `"flash"` | the share of vapour of a mixture lies in a bracket |

A `flash` certificate gives the fractions `z` of a feed, the equilibrium numbers `k`, and a bracket
`lo`, `hi` of the share of vapour. Schema: [`schemas/flash.schema.json`](../../schemas/flash.schema.json);
definitions: `Englib/Chemical/Flash.lean`, `Englib/Cert/Chemical/Flash.lean`.

**What it proves**: a split into vapour and liquid exists, and every split lies in the bracket.
