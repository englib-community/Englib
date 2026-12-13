# Potential network certificates

| `kind` | Claim |
|---|---|
| `"potential-network"` | the potentials and flows of a network (electric, thermal, groundwater) found by a solver are within limits |

A `potential-network` certificate gives the number of `free` nodes, the potentials of the `fixed` nodes, the `branches` (nodes `a`, `b`, conductance `g`, optional flow `limit`), the `sources` at the free nodes and the solver potentials `v`; optionally `R` and a `nodeLimit` for each free node. The checker builds the network matrix itself. Schema:
[`schemas/potential-network.schema.json`](../../schemas/potential-network.schema.json).

**What it proves**: the exact potentials exist, each is within a computed error bound of `v` and below its limit, and every branch flow is within its limit, error included.
