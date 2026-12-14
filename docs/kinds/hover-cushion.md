# Hovercraft cushion certificates

| `kind` | Claim |
|---|---|
| `"hover-cushion"` | the air cushion of a hovercraft needs at most a pressure to carry a weight, and so does any larger cushion |

A `hover-cushion` certificate claims that the air cushion of a hovercraft (or an air-cushion pallet)
needs at most a given pressure to carry a weight, and so does any larger cushion
(`Englib.Maritime.Submersible`): the pressure is `W / A`. Units: N, m², Pa.

**What it does not prove**: static lift only: the air escaping under the skirt needs a flow from the
fans, which is another check.

Schema: [`schemas/hover-cushion.schema.json`](../../schemas/hover-cushion.schema.json);
authoritative definitions: `Englib/Maritime/Submersible.lean`,
`Englib/Cert/Maritime/Cushion.lean`.
