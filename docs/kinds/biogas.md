# Biogas certificates

| `kind` | Claim |
|---|---|
| `"biogas"` | a digester feed gives at least the energy needed |

A `biogas` certificate gives the volatile `solids` fed (kg), the `methaneYield` (m³/kg), the `heatingValue` (MJ/m³) and the `energy` needed (MJ). Schema:
[`schemas/biogas.schema.json`](../../schemas/biogas.schema.json).

**What it proves**: `VS B H` is at least the energy needed.

<!-- validity -->
**Range of validity** (`biogas`). The numbers `methaneYield`, `heatingValue` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
