# Thermal shock certificates

| `kind` | Claim |
|---|---|
| `"thermal-shock"` | a restrained plate survives a sudden temperature change |

A `thermal-shock` certificate gives the Young `modulus` (Pa), the thermal `expansion` (1/K), the `poisson` ratio, the temperature `jump` (K) and the `strength` (Pa). Schema:
[`schemas/thermal-shock.schema.json`](../../schemas/thermal-shock.schema.json).

**What it proves**: the stress `E α ΔT / (1 − ν)` is at most the strength.

**Sign**: a negative `jump` is held to the same strength.

<!-- validity -->
**Range of validity** (`thermal-shock`). The numbers `modulus`, `expansion`, `strength`, `jump` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
