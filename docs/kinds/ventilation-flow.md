# Ventilation flow certificates

| `kind` | Claim |
|---|---|
| `"ventilation-flow"` | a fresh air flow meets both the air changes and the air per person required for a room |

A room needs at least `max (n V) (q p)`: `n` air changes per hour of its volume `V`, and `q` per
person for `p` people (`Englib.Building.Ventilation.required`). The check is exact; a refusal
says which part sets the requirement.

**What it does not prove**: the rates `n` and `q` come from the code or standard that applies, which the certificate
carries and whoever writes it must cite; Englib does not transcribe them. The air is taken as
fully mixed.

**Inputs refused**: a negative `airChanges`, `volume`, `perPerson` or `people`.

Schema: [`schemas/ventilation-flow.schema.json`](../../schemas/ventilation-flow.schema.json);
authoritative definitions: `Englib/Building/Ventilation.lean`,
`Englib/Cert/Building/Ventilation.lean`.
