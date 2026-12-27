# Compounded return certificates

| `kind` | Claim |
|---|---|
| `"compound-return"` | two successive returns compound to at least a return, in either order |

A `compound-return` certificate claims that two successive returns compound to at least a return
(`Englib.Finance.Returns`): `(1 + r₁)(1 + r₂) − 1`, the same in either order, and never more than
compounding their mean twice. Units: returns per period, as fractions.

**What it does not prove**: everything reinvested; fees and taxes only if they are in the returns
given.

**Inputs refused**: a return below −1 (more than everything lost).

Schema: [`schemas/compound-return.schema.json`](../../schemas/compound-return.schema.json);
authoritative definitions: `Englib/Finance/Returns.lean`,
`Englib/Cert/Finance/CompoundReturn.lean`.
