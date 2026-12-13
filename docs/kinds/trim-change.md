# Trim certificates

| `kind` | Claim |
|---|---|
| `"trim-change"` | loading, unloading or moving weights changes the trim of a ship by at most a given amount |

Weights `wᵢ` (t, negative when removed) at levers `dᵢ` (m from the centre of flotation, positive
forward) change the trim by `Σ wᵢ dᵢ / MCT` centimetres, where `MCT` is the moment to change
trim by one centimetre from the hydrostatic tables (`Englib.Maritime.Trim`). The check is exact:
the change is within `maxChange` exactly when `|Σ wᵢ dᵢ| ≤ maxChange × MCT`
(`Trim.within_iff`). A refusal says whether the ship trims by the head or by the stern.

**What it does not prove**: small changes only (MCT and the centre of flotation taken as
constant); the draught change from the added weight, and the stability of the ship, are other
checks.

Schema: [`schemas/trim-change.schema.json`](../../schemas/trim-change.schema.json);
authoritative definitions: `Englib/Maritime/Trim.lean`, `Englib/Cert/Maritime/Trim.lean`.
