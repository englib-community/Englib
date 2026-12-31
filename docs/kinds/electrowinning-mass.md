# Electrowinning certificates

| `kind` | Claim |
|---|---|
| `"electrowinning-mass"` | a current plates at least a mass of metal in a time |

An `electrowinning-mass` certificate claims that a current plates at least a mass of metal in a time
(`Englib.Resources.Electrowinning`, Faraday): `e I t M / (z F)`, with the current efficiency `e`.
The Faraday constant is the exact value `Constants.faraday` (`N_A e`). Units: A, s, g/mol, g.

**What it does not prove**: the current efficiency measured for this cell; the Faraday constant is
the exact N_A e.

**Inputs refused**: a negative `current`, `time` or `molarMass`; `efficiency` outside 0 to 1 (write
90% as `0.9`).

Schema: [`schemas/electrowinning-mass.schema.json`](../../schemas/electrowinning-mass.schema.json);
authoritative definitions: `Englib/Resources/Electrowinning.lean`, `Englib/Core/Constants.lean`,
`Englib/Cert/Resources/Electrowinning.lean`.

<!-- validity -->
**Range of validity** (`electrowinning-mass`). The numbers `efficiency`, `current` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
