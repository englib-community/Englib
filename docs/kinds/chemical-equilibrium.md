# Chemical equilibrium certificates

| `kind` | Claim |
|---|---|
| `"chemical-equilibrium"` | a chemical reaction stops inside a bracket |

A certificate of kind `chemical-equilibrium` gives
`start`, `reactant`, `product`, `constant`, `lo`, `hi`.
Schema: [`schemas/chemical-equilibrium.schema.json`](../../schemas/chemical-equilibrium.schema.json); definitions:
`Englib/Chemical/Equilibrium.lean`, `Englib/Cert/Chemical/Equilibrium.lean`.

**What it proves**: a chemical reaction stops inside a bracket.
