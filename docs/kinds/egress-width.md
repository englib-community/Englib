# Egress width certificates

| `kind` | Claim |
|---|---|
| `"egress-width"` | the exits of a room or a floor are wide enough for its occupants |

At `w` of exit width per person, a total width `W` serves `W / w` people
(`Englib.Building.Egress.capacity`), enough for `P` exactly when `P w ≤ W`
(`Egress.enough_iff`). The check is exact; a refusal gives the width missing.

**What it does not prove**: the width per person comes from the code that applies, which the certificate carries and
whoever writes it must cite; travel distance, the number of exits and their separation are other
checks.

**Inputs refused**: a negative `occupants`.

Schema: [`schemas/egress-width.schema.json`](../../schemas/egress-width.schema.json);
authoritative definitions: `Englib/Building/Egress.lean`,
`Englib/Cert/Building/Egress.lean`.
