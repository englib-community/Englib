# Cardiac output certificates

| `kind` | Claim |
|---|---|
| `"cardiac-output"` | the blood flow is at least a value, from the oxygen used and the oxygen in arterial and venous blood |

A `cardiac-output` certificate claims that the blood flow is at least a given value, from the oxygen
used and the oxygen contents of arterial and mixed venous blood (`Englib.Biomedical.BloodFlow`,
Fick): every flow that balances the oxygen is `use / (a − v)`. This is not medical advice. Units: mL
O₂/min for the use; mL O₂ per L of blood for the contents; L/min for the flow.

**What it does not prove**: a steady state, with the oxygen use and both blood samples taken
together and the venous one mixed. Not medical advice.

Schema: [`schemas/cardiac-output.schema.json`](../../schemas/cardiac-output.schema.json);
authoritative definitions: `Englib/Biomedical/BloodFlow.lean`,
`Englib/Cert/Biomedical/CardiacOutput.lean`.
