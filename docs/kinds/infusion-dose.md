# Infusion dose certificates

| `kind` | Claim |
|---|---|
| `"infusion-dose"` | an infusion pump set to a rate gives, over a time, a dose between two values |

A pump at `r` mL/h of a solution of `C` mg/mL gives, in `t` hours, `r C t / W` mg per kg of body
weight `W` (`Englib.Biomedical.Infusion.dose`); the rate `D W / C` gives exactly the dose rate
`D` (`Infusion.dose_rate`). The check is exact; a refusal gives the rate for the middle of the
range.

**What it does not prove**: a model only, **not medical advice**. The dose range comes from the
prescription; the pump's accuracy, dead volume and line priming are not counted.

Schema: [`schemas/infusion-dose.schema.json`](../../schemas/infusion-dose.schema.json);
authoritative definitions: `Englib/Biomedical/Infusion.lean`,
`Englib/Cert/Biomedical/Infusion.lean`.
