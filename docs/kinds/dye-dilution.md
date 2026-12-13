# Indicator dilution certificates

| `kind` | Claim |
|---|---|
| `"dye-dilution"` | a flow measured by indicator dilution (cardiac output, river discharge) is between two values |

A dose `m` of indicator is injected and the concentration is sampled every `Δt` downstream; the
flow is `m / (Δt Σ cᵢ)` (`Englib.Biomedical.Dilution`, the Stewart–Hamilton method with the
area taken as a sum). The check is exact; the theorem `flow_le_of_ge` adds that samples at
least as high give a flow at most the largest value.

**What it does not prove**: the indicator is well mixed and fully counted; the recirculation
tail must be removed from the samples; the rectangle sum stands for the area. A model only,
**not medical advice**.

Schema: [`schemas/dye-dilution.schema.json`](../../schemas/dye-dilution.schema.json);
authoritative definitions: `Englib/Biomedical/Dilution.lean`,
`Englib/Cert/Biomedical/Dilution.lean`.
