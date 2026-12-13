# Downstream recovery certificates

| `kind` | Claim |
|---|---|
| `"downstream-recovery"` | a train of purification steps keeps at least a given share of the product |

The overall yield of steps in series is the product `∏ yᵢ` of their yields
(`Englib.IndustrialBiotech.Recovery.overall`), at most the yield of any one step
(`Recovery.overall_le`). The check is exact; a refusal names the weakest step.

**What it does not prove**: each step's yield measured on its own; purity and activity are other checks.

Schema: [`schemas/downstream-recovery.schema.json`](../../schemas/downstream-recovery.schema.json);
authoritative definitions: `Englib/IndustrialBiotech/Recovery.lean`,
`Englib/Cert/IndustrialBiotech/Recovery.lean`.
