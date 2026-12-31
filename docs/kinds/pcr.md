# PCR certificates

| `kind` | Claim |
|---|---|
| `"pcr"` | a PCR run gives at least a target number of copies |

A `pcr` certificate gives the `initial` copies, the `efficiency` of a cycle (1 means doubling), the number of `cycles` and the `target`. Schema:
[`schemas/pcr.schema.json`](../../schemas/pcr.schema.json).

**What it proves**: `N₀ (1 + e)ⁿ` is at least the target, also with more cycles or a higher efficiency.

**Inputs refused**: `efficiency` outside 0 to 1 (write 90% as `0.9`).

<!-- validity -->
**Range of validity** (`pcr`). The numbers `efficiency` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
