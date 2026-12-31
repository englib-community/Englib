# Gas heating certificates

| `kind` | Claim |
|---|---|
| `"gas-heating"` | a flow of an ideal gas mixture warmed or cooled at constant pressure takes a given heat (and has a given entropy change), within a tolerance |

The heat capacity of a gas grows with temperature: a constant value, read at room temperature,
underestimates the heat needed to warm air from 300 K to 1200 K by about 7.5%. The checker uses the NASA Glenn
coefficients (B. J. McBride, M. J. Zehe and S. Gordon, NASA TP-2002-211556, 2002) of N₂, O₂, Ar,
CO₂, H₂O, CO, H₂ and CH₄, from 200 K to 6000 K, read from the report by a program and checked
against its Table B1 at 298.15 K (`Englib/Core/Gas/Nasa.lean`, `Tests/Gas.lean`).

The certificate gives the `composition` (gases and mole fractions adding up to 1), the molar
`flow` (mol/s), the temperatures `t1` and `t2` (K), and claims the `heat` (W) within a
`tolerance` (W). Optionally, with the pressures `p1` and `p2` (any one unit), it claims the
`entropy` change (W/K) within an `entropyTolerance`. The checker bounds the enthalpies and
entropies exactly (the logarithms with exact rational bounds) and accepts when both bounds lie
within the tolerance. The enthalpy is proved to be the antiderivative of the heat capacity, and
the entropy that of `c_p/T` (`Gas.Nasa7.hasDerivAt_h`, `hasDerivAt_s`).

It refuses a gas outside the catalog, a temperature outside the ranges of the coefficients,
fractions that do not add up to 1, and a claim outside the tolerance, giving the range the heat
lies in.

**What it does not prove**: ideal gases and ideal mixing (valid at low pressure; water vapour
must not condense, which is not checked), constant composition (no reaction), and the flow,
temperatures and composition given. At 1000 K the report's two fits of a gas meet only
approximately; the checker uses the lower range at 1000 K exactly.

Schema: [`schemas/gas-heating.schema.json`](../../schemas/gas-heating.schema.json);
authoritative definitions: `Englib/Core/Gas.lean`, `Englib/Core/Gas/Mixture.lean`,
`Englib/Cert/Core/Gas/Mixture.lean`.

<!-- validity -->
**Range of validity** (`gas-heating`). The numbers `t1`, `t2`, `p1`, `p2` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
