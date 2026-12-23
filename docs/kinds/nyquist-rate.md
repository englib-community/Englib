# Bit rate certificates

| `kind` | Claim |
|---|---|
| `"nyquist-rate"` | a channel of a given bandwidth carries a bit rate with `2ᵏ` signal levels (Nyquist) |

Over a noiseless channel of bandwidth `B` at most `2 B` symbols pass each second (Nyquist's
limit); with `2ᵏ` levels each symbol carries `k` bits, so the rate is at most `2 B k`
(`Englib.Communications.Nyquist`). The check is exact; the theorem covers any larger number of
levels. A refusal gives the bandwidth needed.

**What it does not prove**: noise limits how many levels can be told apart (Shannon's limit,
not checked here); coding overhead and guard bands are not counted.

Schema: [`schemas/nyquist-rate.schema.json`](../../schemas/nyquist-rate.schema.json);
authoritative definitions: `Englib/Communications/Nyquist.lean`,
`Englib/Cert/Communications/Nyquist.lean`.
