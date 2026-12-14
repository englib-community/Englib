# EIRP limit certificates

| `kind` | Claim |
|---|---|
| `"eirp-limit"` | a transmitter with its antenna radiates at most a limit of EIRP, and so at any lower power |

An `eirp-limit` certificate claims that a transmitter, with its antenna gain and feeder losses,
radiates at most a limit of equivalent isotropic radiated power, and so at any lower power
(`Englib.Communications.Antenna`): in decibels, `EIRP = P + G − L`. Units: dBW (or dBm) for the
power and the limit, dBi for the gain, dB for the losses. The limit comes from the licence or the
regulation that applies, which the certificate carries.

**What it does not prove**: the gain is taken in the direction the limit applies to (the peak gain
covers all). The limit itself comes from the licence or the regulation that applies, with its
issuer, edition and jurisdiction, which the certificate carries.

Schema: [`schemas/eirp-limit.schema.json`](../../schemas/eirp-limit.schema.json);
authoritative definitions: `Englib/Communications/Antenna.lean`,
`Englib/Cert/Communications/Eirp.lean`.
