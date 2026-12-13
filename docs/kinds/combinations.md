# Load combination certificates

| `kind` | Claim |
|---|---|
| `"combinations"` | a linear structure holds under every combination of its actions |

A `combinations` certificate gives, for each check point, the `effects` of each action alone, the `low` and `high` factor of each action, and the `capacity` of each point. Schema:
[`schemas/combinations.schema.json`](../../schemas/combinations.schema.json).

**What it proves**: for every combination with each factor in its range, the effect at every point is at most its capacity in size. The worst combination is found exactly, not by trying cases.
