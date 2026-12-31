# Creep certificates

| `kind` | Claim |
|---|---|
| `"creep-strain"` | a plastic part under a constant stress creeps at most to a given strain by a given time (Kelvin–Voigt) |

Under a constant stress `σ`, a polymer modelled by a spring `E` and a damper side by side
(Kelvin–Voigt) creeps as `ε(t) = σ / E (1 − e^(−t/τ))` (`Englib.Materials.Viscoelastic.creep`),
towards `σ / E`. The certificate claims a strain of at most `maxStrain` at the `time` given; the
checker bounds the exponential exactly, and the theorem covers every earlier time, since creep
only grows (`Viscoelastic.creep_mono`).

**What it does not prove**: a single spring and damper is a rough fit of real polymers, which
creep over many time scales; `E` and `τ` must be fitted to creep tests of the material at the
service temperature and stress, and the claim holds only within the time span of those tests.
Constant stress and temperature.

Schema: [`schemas/creep-strain.schema.json`](../../schemas/creep-strain.schema.json);
authoritative definitions: `Englib/Materials/Viscoelastic.lean`,
`Englib/Cert/Materials/Viscoelastic.lean`.

<!-- validity -->
**Range of validity** (`creep-strain`). The numbers `modulus`, `timeConstant`, `stress`, `time` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
