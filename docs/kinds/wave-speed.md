# Deep-water wave speed certificates

| `kind` | Claim |
|---|---|
| `"wave-speed"` | deep-water waves of a wave number travel at a speed in a range |

A `wave-speed` certificate claims that deep-water waves of a wave number travel at a speed in a
range (`Englib.Maritime.Waves`): the crest speed `ω / k` has the square `g / k`. Units: m/s², rad/m,
m/s.

**What it does not prove**: deep water and small linear waves; the group speed is half of this.

Schema: [`schemas/wave-speed.schema.json`](../../schemas/wave-speed.schema.json);
authoritative definitions: `Englib/Maritime/Waves.lean`,
`Englib/Cert/Maritime/WaveSpeed.lean`.
