# Concrete section certificates

| `kind` | Claim |
|---|---|
| `"concrete-section"` | a reinforced concrete section carries a moment and its steel yields first (no standard is checked) |

A `concrete-section` certificate gives
`width`, `depth`, `steel`, `yield`, `modulus`, `stress`, `ratio`, `strain`, `moment`.
**Inputs refused**: a negative `moment`.

Schema: [`schemas/concrete-section.schema.json`](../../schemas/concrete-section.schema.json); definitions: `Englib/Civil/Concrete/Section.lean`,
`Englib/Cert/Civil/Concrete/Section.lean`.

**What it proves**: a reinforced concrete section carries a moment and its steel yields first (no standard is checked).
