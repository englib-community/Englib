# Drinking water certificates

| `kind` | Claim |
|---|---|
| `"drinking-water"` | a sample respects the parametric values of a chosen jurisdiction |

A `drinking-water` certificate gives a sample of water, its date and whether it was taken at the
outlet of a water treatment works, and the concentrations measured in mg/L, and claims that it
respects every clause of a regulation that applies to it. The jurisdiction is a parameter;
transcribed so far: the European Union, Directive (EU) 2020/2184, Annex I, Part B (`eu-2020-2184`):
nitrate, nitrite, the condition `[nitrate]/50 + [nitrite]/3 ≤ 1`, nitrite ex works, arsenic,
antimony, benzene and lead (10 µg/L before 12 January 2036, 5 µg/L from that date). Schema:
[`schemas/drinking-water.schema.json`](../../schemas/drinking-water.schema.json); authoritative
definitions: `Englib/Environmental/DrinkingWater.lean`,
`Englib/Cert/Environmental/DrinkingWater.lean`.

| Field | Type | Meaning |
|---|---|---|
| `jurisdiction` | `"EU"` or an ISO 3166-1 code | where the regulation has force |
| `law` | `"eu-2020-2184"` | named, versioned regulation |
| `date` | integer `yyyymmdd` | date of the sample |
| `exWorks` | boolean | taken at the outlet of a water treatment works |
| `measured` | list of `{ "parameter", "value" }` | concentrations, mg/L; each parameter once |

**What it proves** (`VerifiedDrinkingWater.complies`): every transcribed clause that applies to the
sample holds. A parameter not measured is not checked.

**Limits.** Other parameters, the points of compliance (Article 6), sampling and analysis,
derogations and national stricter values are not covered. Not reviewed by a lawyer or a water
quality expert.

**Error messages**: unknown `jurisdiction`, `law` or parameter, a parameter given twice, negative
concentration, `Annex I, Part B, Nitrate and Nitrite, notes: not met (nitrate/50 + nitrite/3 at
most 1)`.
