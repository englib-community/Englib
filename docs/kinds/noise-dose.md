# Occupational noise dose certificates

| `kind` | Claim |
|---|---|
| `"noise-dose"` | a worker's day respects the permissible noise exposure of a chosen country |

A `noise-dose` certificate gives a worker's day as periods at constant sound levels (dBA, slow
response) with their hours, and claims that the combined dose, the sum of the time at each level
over the time permitted at it, is at most one. The country is a parameter; transcribed so far: the
United States, 29 CFR 1910.95, Table G-16 and its footnote 1 (`29-cfr-1910-95`). Schema:
[`schemas/noise-dose.schema.json`](../../schemas/noise-dose.schema.json); authoritative
definitions: `Englib/Mechanical/NoiseExposure.lean`, `Englib/Cert/Mechanical/NoiseExposure.lean`.

| Field | Type | Meaning |
|---|---|---|
| `country` | ISO 3166-1 code, e.g. `"US"` | country of the regulation |
| `law` | `"29-cfr-1910-95"` | named, versioned regulation |
| `periods` | list of `{ "level", "hours" }` | sound level in dBA and time in hours |

**What it proves** (`VerifiedNoiseDose.complies`): the combined dose, read conservatively, is at
most one.

**Limits.** The table lists levels from 90 to 115 dBA. A level between two rows is given the time of
the next row up, which never permits more than the table or the formula of Appendix A; levels from
80 dBA are counted, at the 90 dBA time when below it; levels above 115 dBA are refused. So **a
refusal does not prove a breach**. Impulsive noise, the hearing conservation programme and how the
levels are measured are not covered. Not reviewed by a lawyer or an occupational hygienist.

**Error messages**: unknown `country` or `law`, negative time, `Table G-16 and its footnote 1: 118
dBA is above the table`, `the combined dose is 1.25, more than 1`.
