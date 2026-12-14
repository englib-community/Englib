# ALOHA throughput certificates

| `kind` | Claim |
|---|---|
| `"aloha-throughput"` | pure ALOHA at an offered load gets at least a throughput, at most `1/(2e)` |

An `aloha-throughput` certificate claims that pure ALOHA at an offered load gets at least a
throughput (`Englib.Communications.Aloha`): `G e^(−2G)`, with the exponential bounded exactly, and
never more than `1 / (2e)`. Units: frames per frame time.

**What it does not prove**: Poisson offered load, both frames lost in a collision, no capture.

Schema: [`schemas/aloha-throughput.schema.json`](../../schemas/aloha-throughput.schema.json);
authoritative definitions: `Englib/Core/Elementary/Exp.lean`,
`Englib/Cert/Communications/AlohaThroughput.lean`.
