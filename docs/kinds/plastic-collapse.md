# Plastic collapse certificates

| `kind` | Claim |
|---|---|
| `"plastic-collapse"` | a ductile structure carries a required load factor, with its collapse factor bracketed |

A `plastic-collapse` certificate gives the equilibrium matrix `A` (degrees of freedom × members), the member `capacity`, the load pattern `p`, a static solution (`factor` and member forces `s`), a mechanism `v` and the `required` factor. Schema:
[`schemas/plastic-collapse.schema.json`](../../schemas/plastic-collapse.schema.json).

**What it proves**: forces within capacity carry `required × p`, and no static factor exceeds the factor of the mechanism, so the collapse factor lies between `factor` and that of `v`. Rigid, perfectly plastic members; buckling is not checked.
