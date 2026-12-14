# Nerve stimulus certificates

| `kind` | Claim |
|---|---|
| `"stimulus-current"` | a stimulator reaches the threshold of a nerve or muscle within its current limit, with a pulse width and every longer one |

A `stimulus-current` certificate claims that a stimulator able to give at most a current `I_max`
reaches the threshold of a nerve or muscle with pulses of width `t`, and with every longer pulse
(`Englib.Biomedical.StrengthDuration`, Lapicque): the threshold current is `I_rh (1 + c / t)`. This
is not medical advice. Units: one current unit (mA) for the rheobase and the limit; one time unit
(ms) for the chronaxie and the width.

**What it does not prove**: Lapicque's strength-duration curve, with the rheobase and chronaxie
measured for this tissue. Not medical advice: the limits on charge, charge density and current that
keep tissue safe are other checks.

Schema: [`schemas/stimulus-current.schema.json`](../../schemas/stimulus-current.schema.json);
authoritative definitions: `Englib/Biomedical/StrengthDuration.lean`,
`Englib/Cert/Biomedical/Stimulus.lean`.
