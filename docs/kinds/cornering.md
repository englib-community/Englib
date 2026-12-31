# Cornering certificates

| `kind` | Claim |
|---|---|
| `"cornering"` | a car takes a flat curve at a given speed without sliding and without tipping |

In a flat curve of radius `r` at the speed `v`, the tyres hold when `v² ≤ μ g r` (grip `μ`), and
the car does not tip when `v² h ≤ g r b / 2` (centre of mass at the height `h`, wheels `b` apart)
(`Englib.Automotive.Cornering`). The check is exact; the theorems cover every lower speed and,
for grip, every wider curve. A car whose centre of mass is low (`μ h ≤ b / 2`) always slides
before it tips (`Cornering.upright_of_grips`); a tall vehicle with grippy tyres may tip first,
and the checker says which limit is reached.

**What it does not prove**: a flat curve (no bank), steady speed, a rigid car (no springs, no
load transfer between axles), no wind; the grip of the tyres on the surface, wet or dry, from
tests; the acceleration of gravity, given in the certificate.

Schema: [`schemas/cornering.schema.json`](../../schemas/cornering.schema.json);
authoritative definitions: `Englib/Automotive/Cornering.lean`,
`Englib/Cert/Automotive/Cornering.lean`.

<!-- validity -->
**Range of validity** (`cornering`). The numbers `grip`, `speed` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
