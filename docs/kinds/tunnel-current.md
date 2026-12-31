# Tunnel current certificates

| `kind` | Claim |
|---|---|
| `"tunnel-current"` | the current across a gap is at most a value, and so across any wider gap |

A `tunnel-current` certificate claims that the current across a gap (a scanning tunnelling
microscope, a thin insulator) is at most a given value, and so across any wider gap
(`Englib.Nanotechnology.Tunneling`): it falls as `I₀ e^(−2κd)`. The checker bounds the exponential
exactly. Units: one current unit; 1/nm for `κ` and nm for the gap (or any consistent pair).

**What it does not prove**: a rectangular barrier with one decay constant and a prefactor fitted to
measurements; image forces and the bias change the decay.

Schema: [`schemas/tunnel-current.schema.json`](../../schemas/tunnel-current.schema.json);
authoritative definitions: `Englib/Nanotechnology/Tunneling.lean`,
`Englib/Cert/Nanotechnology/TunnelCurrent.lean`.

<!-- validity -->
**Range of validity** (`tunnel-current`). The numbers `decay`, `gap` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
