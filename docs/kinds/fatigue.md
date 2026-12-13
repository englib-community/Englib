# Fatigue certificates

| `kind` | Claim |
|---|---|
| `"fatigue"` | the damage of repeated loads is within a limit, inside the range of the tests |

A `fatigue` certificate gives the curve (life `constant / S ^ slope` at the stress range `S`), the
`limit` of the damage, the `history` (a list of `stress` range and number of `cycles`), `tests` and
`conditions`. Schema: [`schemas/fatigue.schema.json`](../../schemas/fatigue.schema.json); definitions:
`Englib/Materials/Fatigue.lean`, `Englib/Cert/Materials/Fatigue.lean`.

**Range.** Every stress range of the history is compared with the parameter `stress` of the tests.

**What it proves** (`VerifiedFatigue.damage_le`): the sum of cycles over lives is within the limit.
That this rule and this curve are right for the part is evidence.
