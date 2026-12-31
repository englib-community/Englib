# Crack certificates

| `kind` | Claim |
|---|---|
| `"crack"` | a crack is too small to grow suddenly (fracture mechanics) |

A `crack` certificate gives `shape` (factor `Y`), `stress` (MPa), `size` (crack depth, m) and `toughness` (`K_IC`, MPa √m). Schema:
[`schemas/crack.schema.json`](../../schemas/crack.schema.json).

**What it proves**: `Y σ √(π a) ≤ K_IC`, also for any smaller stress or crack. When it fails, the checker gives the largest crack allowed at that stress.

<!-- validity -->
**Range of validity** (`crack`). The numbers `shape`, `toughness`, `stress` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
