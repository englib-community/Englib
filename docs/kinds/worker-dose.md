# Worker dose certificates

| `kind` | Claim |
|---|---|
| `"worker-dose"` | monthly doses respect the limits for workers of a chosen country |

A `worker-dose` certificate gives the monthly doses of a worker and claims
that they respect a regulation. The country is a parameter; only France is
transcribed so far (Code du travail, R. 4451-6 to R. 4451-8). Schema:
[`schemas/worker-dose.schema.json`](../../schemas/worker-dose.schema.json);
authoritative definitions: `Englib/Resources/Nuclear/DoseLimits.lean`,
`Englib/Cert/Resources/Nuclear/WorkerDose.lean`.

| Field | Type | Meaning |
|---|---|---|
| `country` | ISO 3166-1 two-letter code, e.g. `"FR"` | country of the regulation |
| `law` | `"code-travail-dose-v1"` | named, versioned regulation of that country |
| `reading` | `"calendar-months"` or `"any-day"` | when a period of consecutive months may start |
| `group` | `"adult"` or `"young"` | eighteen or more; sixteen or seventeen |
| `wholeBody`, `skin`, `extremities`, `lens` | rationals, same length | mSv per month, oldest first; `skin` is the most exposed 1 cm² |
| `unborn` | rational | optional: mSv from the declaration of pregnancy to birth |

**What it proves** (`VerifiedWorkerDose.compliesGiven`): every worker whose
real doses are bounded by these totals complies with the transcribed articles.
With `unborn`, one duty remains to be shown by evidence: keeping that dose as
low as reasonably possible.

**Limits.** The French text does not say on which day the twelve months may start. With
`any-day`, thirteen months are checked against the limit: a refusal does not
prove a breach. Doses before the first month are not counted. Emergencies,
radon, zones, classification and the public are not covered. Not reviewed by a
lawyer or a radiation protection expert.

**Error messages**: shape errors, `negative dose`, unknown `country`, `law`, `reading` or
`group`, `R. 4451-6: wholeBody exceeds 20 mSv over …`, `R. 4451-7: unborn must
be below 1 mSv`.
