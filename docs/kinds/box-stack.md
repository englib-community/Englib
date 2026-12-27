# Box stacking certificates

| `kind` | Claim |
|---|---|
| `"box-stack"` | a stack of boxes can stand: the bottom box carries the others within its compression strength and a safety factor |

A `box-stack` certificate claims that `n` boxes of weight `w` can be stacked: the bottom box carries
`(n − 1) w`, which times a safety factor `s` stays at most its compression strength (BCT)
(`Englib.Manufacturing.Packaging`); fewer boxes are safe too. Units: N (or kgf) for the weight and
the strength; the factor has none.

**What it does not prove**: boxes stacked squarely, corners on corners; the safety factor for
storage time, humidity and handling comes from the method used.

**Inputs refused**: no box at all; a negative `strength`.

Schema: [`schemas/box-stack.schema.json`](../../schemas/box-stack.schema.json);
authoritative definitions: `Englib/Manufacturing/Packaging.lean`,
`Englib/Cert/Manufacturing/BoxStack.lean`.
