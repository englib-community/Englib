# Repeated dosing certificates

| `kind` | Claim |
|---|---|
| `"dose-accumulation"` | repeated equal doses never raise the peak concentration above a limit |

A `dose-accumulation` certificate claims that repeated equal doses never raise the peak
concentration above a limit (`Englib.Biomedical.Pharmacokinetics`): with the rise `d` from one dose
and the fraction `r` left after one interval, every peak is at most `d / (1 − r)`. Units: one
concentration unit; the fraction has none.

**What it does not prove**: linear one-compartment kinetics, instant absorption and equal intervals;
the limit comes from the labelling or the prescriber.

Schema: [`schemas/dose-accumulation.schema.json`](../../schemas/dose-accumulation.schema.json);
authoritative definitions: `Englib/Biomedical/Pharmacokinetics.lean`,
`Englib/Cert/Biomedical/DoseAccumulation.lean`.
