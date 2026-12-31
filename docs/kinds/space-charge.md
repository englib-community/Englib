# Space-charge-limited current certificates

| `kind` | Claim |
|---|---|
| `"space-charge"` | a film carries at least a current density when the current is limited by its own space charge |

A `space-charge` certificate claims that a film carries at least a current density when the current
is limited by its own space charge (`Englib.Materials.SpaceCharge`, Mott–Gurney): the current is
`9/8 ε μ V² / L³`, and twice as thick a film carries eight times less. Units: F/m, m²/(V·s), V, m,
A/m².

**What it does not prove**: one carrier type, no traps and ohmic injection (Mott–Gurney); traps
lower the current, and the built-in voltage must be subtracted first.

Schema: [`schemas/space-charge.schema.json`](../../schemas/space-charge.schema.json);
authoritative definitions: `Englib/Materials/SpaceCharge.lean`,
`Englib/Cert/Materials/SpaceCharge.lean`.

<!-- validity -->
**Range of validity** (`space-charge`). The numbers `voltage`, `thickness`, `mobility` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
