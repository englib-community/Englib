# Radio link certificates

| `kind` | Claim |
|---|---|
| `"radio-link"` | a free-space radio link delivers at least the receiver's sensitivity times a margin, at a distance and every shorter one |

In free space the power received at the distance `d` is `P Gt Gr (λ / 4π)² / d²` (Friis;
`Englib.Communications.Radio.friis` and `received`): power sent `P`, antenna gains `Gt` and `Gr`,
wavelength `λ`. The certificate claims that this is at least the receiver's `sensitivity` times
a `margin`; the checker bounds `π` exactly and the theorem covers every shorter distance. All
values are linear (W, not dBm; a gain of 20 dBi is 100), so that the check stays exact.

**What it does not prove**: free space, far from the antennas: no ground reflection, walls,
rain, foliage or obstacles in the Fresnel zone; aligned antennas; cable and connector losses
must be counted in the gains; noise and interference set the sensitivity, which comes from the
receiver's data.

**Inputs refused**: a negative `sensitivity`.

Schema: [`schemas/radio-link.schema.json`](../../schemas/radio-link.schema.json);
authoritative definitions: `Englib/Communications/Radio.lean`,
`Englib/Cert/Communications/Radio.lean`.
