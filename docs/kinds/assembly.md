# Assembly certificates

| `kind` | Claim |
|---|---|
| `"assembly"` | an assembly order exists; what must come off to reach a part |

Some parts are in the way of others: a cover is in the way of the pump under it. So the pump goes
in before the cover, and the cover comes off before the pump.

An `assembly` certificate gives `parts` (names) and `inTheWay` (pairs: `blocker` is in the way
of `part`). Optional: `order`, the order you plan; `reach`, parts to reach for maintenance.

**What it proves.**
- `VerifiedAssembly.before`: every part goes in before the parts in its way. Englib finds such
  an order, or checks yours.
- `VerifiedAssembly.removal_exact`: for each part to reach, the list of parts to take off is
  exactly what must come off. Nothing is missing, and nothing extra is listed.

**Report.**
- `to reach pump, take off coupling guard, cover, pipe flange, coupling, in that order`.
- A loop makes any order impossible, and the loop is named: `these parts are in each other's
  way, in a loop: C → B → A → C (each is in the way of the next)`.
- A planned order that is wrong names the first problem and gives an order that works.

Not checked: room to move each part in and out, tools, lifting.

Schema: [`schemas/assembly.schema.json`](../../schemas/assembly.schema.json); definitions:
`Englib/Practice/Assembly.lean`, `Englib/Cert/Practice/Assembly.lean`.
