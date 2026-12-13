# Sampling certificates

| `kind` | Claim |
|---|---|
| `"sampling"` | both risks of a sampling plan are small |

A certificate of kind `sampling` gives
`size`, `allowed`, `good`, `refuse`, `bad`, `miss`.
Schema: [`schemas/sampling.schema.json`](../../schemas/sampling.schema.json); definitions:
`Englib/Manufacturing/Quality.lean`, `Englib/Cert/Manufacturing/Quality.lean`.

**What it proves**: both risks of a sampling plan are small.
