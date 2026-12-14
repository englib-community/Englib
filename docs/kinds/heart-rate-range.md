# Heart rate range certificates

| `kind` | Claim |
|---|---|
| `"heart-rate-range"` | every beat of a recording has a rate inside a range |

An interval of `RR` seconds between two beats is a rate of `60 / RR` beats per minute
(`Englib.Biomedical.HeartRate`). The checker checks every interval exactly; the theorem covers every
interval between two recorded ones too, and a refusal names the first beat out of range.

**What it does not prove**: the intervals come from detected beats: missed or extra beats change
them. Not medical advice: the range comes from whoever asks.

Schema: [`schemas/heart-rate-range.schema.json`](../../schemas/heart-rate-range.schema.json);
authoritative definitions: `Englib/Biomedical/HeartRate.lean`,
`Englib/Cert/Biomedical/HeartRateRange.lean`.
