# Recycling cap certificates

| `kind` | Claim |
|---|---|
| `"recycling-cap"` | a mass of new material, with a share recovered each round, gives at most a total use after any number of rounds |

A `recycling-cap` certificate claims an upper bound on how much use a mass of new material gives
when a share `r` is recovered and used again each round (`Englib.Environmental.LifeCycle`): after
any number of rounds, the total used is at most `m / (1 − r)`. It refuses claims of more material
than recycling can give. Units: one mass unit; the recovered share is a fraction.

**What it does not prove**: the same share recovered every round, with no loss of quality; the
certificate bounds claims from above and says nothing about the environmental cost of recycling.

Schema: [`schemas/recycling-cap.schema.json`](../../schemas/recycling-cap.schema.json);
authoritative definitions: `Englib/Environmental/LifeCycle.lean`,
`Englib/Cert/Environmental/RecyclingCap.lean`.
