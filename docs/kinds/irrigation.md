# Irrigation certificates

| `kind` | Claim |
|---|---|
| `"irrigation"` | the water applied plus the rain covers the need of a crop |

An `irrigation` certificate gives `kc`, `et0` (mm), `rain` (mm, effective), `efficiency` (0 to 1) and `applied` (mm). Schema:
[`schemas/irrigation.schema.json`](../../schemas/irrigation.schema.json).

**What it proves**: the water reaching the crop plus the rain covers its need; the water applied is at least the gross need.

**Inputs refused**: a negative `kc`, `et0` or `rain`.

<!-- validity -->
**Range of validity** (`irrigation`). The numbers `kc`, `et0`, `efficiency` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
