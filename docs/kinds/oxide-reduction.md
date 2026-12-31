# Oxide reduction certificates

| `kind` | Claim |
|---|---|
| `"oxide-reduction"` | a reduction reaction can run at a temperature and at any higher one |

An `oxide-reduction` certificate claims that a reduction reaction (an oxide reduced by carbon or
hydrogen) can run at a temperature, and at any higher one (`Englib.Resources.Ellingham`): with `ΔG =
ΔH − T ΔS` and the entropy growing, it runs exactly from `T = ΔH / ΔS`. Units: J/mol, J/(mol·K), K.

**What it does not prove**: ΔH and ΔS constant over the temperatures covered, pure phases at
standard pressure; thermodynamics says that it can run, not how fast.

**Inputs refused**: a negative `temperature`.

Schema: [`schemas/oxide-reduction.schema.json`](../../schemas/oxide-reduction.schema.json);
authoritative definitions: `Englib/Resources/Ellingham.lean`,
`Englib/Cert/Resources/OxideReduction.lean`.

<!-- validity -->
**Range of validity** (`oxide-reduction`). The numbers `temperature` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
