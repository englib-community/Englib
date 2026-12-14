# Ambient air quality certificates

| `kind` | Claim |
|---|---|
| `"air-quality"` | a year of averages of one pollutant respects the limit values of a chosen jurisdiction |

An `air-quality` certificate gives the averages of one pollutant over one period (hour, day or
calendar year), for one calendar year at one sampling point, in µg/m³, and claims that they respect
every limit value of a regulation on that pollutant and period. The jurisdiction is a parameter;
transcribed so far: the European Union, Directive (EU) 2024/2881, Annex I, Section 1, Table 2
(`eu-2024-2881-2026`, limit values to be attained by 11 December 2026) and Table 1
(`eu-2024-2881-2030`, by 1 January 2030). Schema:
[`schemas/air-quality.schema.json`](../../schemas/air-quality.schema.json); authoritative
definitions: `Englib/Environmental/AirQuality.lean`, `Englib/Cert/Environmental/AirQuality.lean`.

| Field | Type | Meaning |
|---|---|---|
| `jurisdiction` | `"EU"` or an ISO 3166-1 code | where the regulation has force |
| `law` | `"eu-2024-2881-2026"`, `"eu-2024-2881-2030"` | named, versioned regulation |
| `pollutant` | `"pm25"`, `"pm10"`, `"no2"`, `"so2"`, `"benzene"` | the pollutant |
| `period` | `"hour"`, `"day"`, `"year"` | the averaging period |
| `values` | rationals | the averages of the calendar year, µg/m³ (one for a yearly limit) |

**What it proves** (`VerifiedAirQuality.complies`): no more averages are above each limit value
on that pollutant and period than the regulation allows in a calendar year. "Exceeded" is read as
strictly above.

**Limits.** Only PM2.5, PM10, nitrogen dioxide, sulphur dioxide and benzene are transcribed;
carbon monoxide, lead, target values, alert thresholds and postponed deadlines are not. That the
averages were measured or modelled as the directive requires is evidence outside the check. Not
reviewed by a lawyer or an air quality expert.

**Error messages**: unknown `jurisdiction`, `law`, `pollutant` or `period`; no limit value for that
pollutant and period; `Annex I, Section 1, Table 2: 36 daily averages above 50 µg/m³, more than the
35 allowed`.
