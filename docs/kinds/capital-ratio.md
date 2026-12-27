# Capital ratio certificates

| `kind` | Claim |
|---|---|
| `"capital-ratio"` | a bank's capital is at least a minimum share of its risk-weighted assets |

Each exposure `aᵢ` counts with its risk weight `wᵢ`; the capital ratio is `C / Σ wᵢ aᵢ`
(`Englib.Finance.CapitalRatio`). The certificate claims that it is at least the minimum; the
check is exact. The theorem adds that any lower weights keep the risk-weighted assets within
what the capital covers (`CapitalRatio.rwa_mono`). A refusal gives the capital missing.

**What it does not prove**: the weights and the minimum come from the prudential rules that
apply (with their buffers), which the certificate carries and whoever writes it must cite;
Englib does not transcribe them. The exposures and the capital are taken as reported.

**Inputs refused**: a negative `weights`.

Schema: [`schemas/capital-ratio.schema.json`](../../schemas/capital-ratio.schema.json);
authoritative definitions: `Englib/Finance/CapitalRatio.lean`,
`Englib/Cert/Finance/CapitalRatio.lean`.
