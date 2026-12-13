# Landauer certificates

| `kind` | Claim |
|---|---|
| `"landauer"` | a nanoscale conductor conducts at least a required conductance |

A `landauer` certificate gives the conductance quantum `G₀` (S), one `transmission` per channel and the `required` conductance (S). Schema:
[`schemas/landauer.schema.json`](../../schemas/landauer.schema.json).

**What it proves**: `G₀ ∑ Tᵢ` is at least the requirement, and the requirement is at most `N G₀`.
