# Design-code certificates

| `kind` | Claim |
|---|---|
| `"design-code"` | demand at most capacity in every check of a cited law or standard, for every input in range (the copy of the rule needs review) |

A `design-code` certificate gives the exact reference of a law, regulation or standard (`rule`:
`issuer`, `identifier`, `edition`, `jurisdiction` as an ISO 3166 code, `"EU"` or `"none"`, and
`force`), the `inputs` with their ranges, and `checks`: each has a `name`, the `clause`, and two
formulas (written as for `robust`), `demand` and `capacity`. Schema:
[`schemas/design-code.schema.json`](../../schemas/design-code.schema.json); definitions:
`Englib/Core/Compliance.lean`, `Englib/Cert/Core/DesignCode.lean`.

**What it proves**: for every value of the inputs in their ranges, every demand is at most its
capacity, so the case complies with the rule **as copied into the certificate**
(`VerifiedDesignCode.complies`). **What it does not prove**: that the copy is faithful, that the
text is in force and covers the case, or that the ranges cover the real case. Englib ships no
text of any code and writes no rule from memory: the author copies the formulas from the official
text, and a qualified person must review them. The verdict always lists this review as evidence
still needed.
