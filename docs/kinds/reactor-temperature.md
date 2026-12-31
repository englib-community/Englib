# Cooled reactor temperature certificates

| `kind` | Claim |
|---|---|
| `"reactor-temperature"` | every steady state of a cooled stirred tank with these data is at most at a temperature |

A `reactor-temperature` certificate claims that a steady, cooled, stirred tank reactor stays at most
at a temperature (`Englib.Chemical.HotReactor`): with the feed temperature `T₀`, the adiabatic rise
`J`, the conversion `X`, the cooling number `u` and the coolant temperature `Tc`, the heat balance
`J X = (T − T₀) + u (T − Tc)` gives `T = (T₀ + u Tc + J X) / (1 + u)`. Units: K for the temperatures
and the rise; the conversion and the cooling number have none.

**What it does not prove**: a steady, well-mixed tank; the conversion at this temperature comes from
the kinetics, and start-up, runaway and multiple steady states are other checks.

**Inputs refused**: `conversion` outside 0 to 1 (write 90% as `0.9`).

Schema: [`schemas/reactor-temperature.schema.json`](../../schemas/reactor-temperature.schema.json);
authoritative definitions: `Englib/Chemical/HotReactor.lean`,
`Englib/Cert/Chemical/ReactorTemperature.lean`.

<!-- validity -->
**Range of validity** (`reactor-temperature`). The numbers `cooling`, `feedTemperature`, `coolantTemperature` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
