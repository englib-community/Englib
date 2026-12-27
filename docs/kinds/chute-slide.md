# Chute sliding certificates

| `kind` | Claim |
|---|---|
| `"chute-slide"` | bulk material slides down a chute with at least an acceleration |

A `chute-slide` certificate claims that bulk material slides down a chute, with at least an
acceleration (`Englib.OtherEngineering.Chute`): `g (s − μ c)`, positive exactly when `μ c < s`.
Units: m/s²; sine, cosine and friction have none.

**What it does not prove**: a sliding block with Coulomb friction; cohesion and internal friction
change real flow.

**Inputs refused**: a negative `friction`; `sine` or `cosine` outside 0 to 1 (write 90% as `0.9`).

Schema: [`schemas/chute-slide.schema.json`](../../schemas/chute-slide.schema.json);
authoritative definitions: `Englib/OtherEngineering/Chute.lean`,
`Englib/Cert/OtherEngineering/ChuteSlide.lean`.
