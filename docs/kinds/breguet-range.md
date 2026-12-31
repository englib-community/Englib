# Aircraft range certificates

| `kind` | Claim |
|---|---|
| `"breguet-range"` | an aircraft in cruise flies at least a given distance (Breguet range) |

In cruise at a constant speed `V` (m/s), lift-to-drag ratio `L/D` and thrust specific fuel
consumption `c` (1/s), an aircraft whose weight goes from `W₀` to `W₁` flies
`(V / c) (L/D) ln(W₀ / W₁)` (`Englib.Aerospace.Range.distance`). The certificate gives these
values and the smallest range claimed, `minRange` (m). The checker bounds the logarithm exactly
from below and accepts when the bound reaches the claim; otherwise it gives the range shown.

**What it does not prove**: constant speed, `L/D` and fuel consumption over the cruise (use
values that hold for the whole cruise, or split it); climb, descent, wind and reserve fuel are
not included; the weights are those given.

Schema: [`schemas/breguet-range.schema.json`](../../schemas/breguet-range.schema.json);
authoritative definitions: `Englib/Aerospace/Range.lean`, `Englib/Cert/Aerospace/Range.lean`.

<!-- validity -->
**Range of validity** (`breguet-range`). The numbers `liftToDrag`, `fuelConsumption`, `speed` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
