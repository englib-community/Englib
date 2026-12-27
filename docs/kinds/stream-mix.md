# Two-stream mixing certificates

| `kind` | Claim |
|---|---|
| `"stream-mix"` | mixing two streams gives a concentration at most a limit |

A `stream-mix` certificate claims that mixing two streams gives a concentration at most a limit
(`Englib.Chemical.Mixing`): the mix is `(m₁ c₁ + m₂ c₂) / (m₁ + m₂)`, never richer than the richer
stream. Units: one flow unit and one concentration unit.

**What it does not prove**: full mixing and no reaction, flows and concentrations on one basis; the
limit comes from the permit or specification that applies.

**Inputs refused**: a negative `concentration1` or `concentration2`.

Schema: [`schemas/stream-mix.schema.json`](../../schemas/stream-mix.schema.json);
authoritative definitions: `Englib/Chemical/Mixing.lean`,
`Englib/Cert/Chemical/StreamMix.lean`.
