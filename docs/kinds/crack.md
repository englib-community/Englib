# Crack certificates

| `kind` | Claim |
|---|---|
| `"crack"` | a crack is too small to grow suddenly (fracture mechanics) |

A `crack` certificate gives `shape` (factor `Y`), `stress` (MPa), `size` (crack depth, m) and `toughness` (`K_IC`, MPa √m). Schema:
[`schemas/crack.schema.json`](../../schemas/crack.schema.json).

**What it proves**: `Y σ √(π a) ≤ K_IC`, also for any smaller stress or crack. When it fails, the checker gives the largest crack allowed at that stress.
