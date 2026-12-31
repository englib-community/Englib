# Chemical equilibrium certificates

| `kind` | Claim |
|---|---|
| `"chemical-equilibrium"` | a chemical reaction stops inside a bracket |

A certificate of kind `chemical-equilibrium` gives
`start`, `reactant`, `product`, `constant`, `lo`, `hi`.
Schema: [`schemas/chemical-equilibrium.schema.json`](../../schemas/chemical-equilibrium.schema.json); definitions:
`Englib/Chemical/Equilibrium.lean`, `Englib/Cert/Chemical/Equilibrium.lean`.

**What it proves**: a chemical reaction stops inside a bracket.

<!-- validity -->
**Range of validity** (`chemical-equilibrium`). The numbers `constant` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. The block must also state the conditions `temperature` (`conditions`: where they were measured). See [what each kind validates](../validation.md).
<!-- /validity -->
