# Piezoelectric stack certificates

| `kind` | Claim |
|---|---|
| `"piezo-stroke"` | a stack of piezoelectric layers moves at least a distance at a voltage, and so does any stack with more layers |

A `piezo-stroke` certificate claims that a stack of `n` piezoelectric layers moves at least a given
distance at a voltage, and so does any stack with more layers (`Englib.Materials.Piezo`): each layer
moves `d₃₃ V`, so the stack moves `n d₃₃ V`. Units: m/V for the coefficient, V, m.

**What it does not prove**: the free stroke with `d₃₃` at this voltage and temperature; a load or a
stiff mount reduces it, and the field must stay below the depolarising one.

Schema: [`schemas/piezo-stroke.schema.json`](../../schemas/piezo-stroke.schema.json);
authoritative definitions: `Englib/Materials/Piezo.lean`,
`Englib/Cert/Materials/PiezoStroke.lean`.

<!-- validity -->
**Range of validity** (`piezo-stroke`). The numbers `coefficient`, `voltage` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
