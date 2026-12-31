# River oxygen sag certificates

| `kind` | Claim |
|---|---|
| `"oxygen-sag"` | the oxygen deficit of a river downstream of a discharge stays at most a value at a travel time |

An `oxygen-sag` certificate claims that, downstream of a discharge, the oxygen deficit of a river
stays at most a value at a given travel time (`Englib.Environmental.River`, Streeter–Phelps): with
deoxygenation `k`, reaeration `r`, the oxygen demand `L` and the initial deficit `D₀`, the deficit
is `k L / (r − k) (e^(−kt) − e^(−rt)) + D₀ e^(−rt)`. The checker bounds each exponential exactly.
Units: 1/d for the rates, d for the time, mg/L for the demand and the deficits.

**What it does not prove**: the Streeter–Phelps model: one discharge, steady plug flow and
first-order rates fitted for this river and temperature. Photosynthesis, the oxygen demand of the
sediment and other discharges are not counted. The deficit allowed comes from the water quality
rules that apply.

Schema: [`schemas/oxygen-sag.schema.json`](../../schemas/oxygen-sag.schema.json);
authoritative definitions: `Englib/Environmental/River.lean`,
`Englib/Cert/Environmental/OxygenSag.lean`.

<!-- validity -->
**Range of validity** (`oxygen-sag`). The numbers `deoxygenation`, `reaeration`, `time` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
