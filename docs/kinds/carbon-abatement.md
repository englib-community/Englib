# Carbon abatement certificates

| `kind` | Claim |
|---|---|
| `"carbon-abatement"` | a project that avoids CO₂ pays for itself at a carbon price, and at any higher price |

A `carbon-abatement` certificate claims that a project that avoids `t` tonnes of CO₂ for a cost `C`
pays for itself at a carbon price `p`, and at any higher price (`Englib.Finance.CarbonPrice`): it
pays exactly when its cost per tonne `C / t` is at most the price. Units: one currency for the cost
and the price per tonne; tonnes of CO₂.

**What it does not prove**: the cost and the tonnes avoided are inputs, over the same life and
discounted the same way; the tonnes are counted against a baseline that the certificate does not
check.

Schema: [`schemas/carbon-abatement.schema.json`](../../schemas/carbon-abatement.schema.json);
authoritative definitions: `Englib/Finance/CarbonPrice.lean`,
`Englib/Cert/Finance/CarbonAbatement.lean`.
