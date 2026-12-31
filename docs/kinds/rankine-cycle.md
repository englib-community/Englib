# Steam cycle certificates

| `kind` | Claim |
|---|---|
| `"rankine-cycle"` | a steam cycle gives at least a net power and an efficiency, with the water and steam values of IAPWS-IF97, and its turbine and pump obey the second law |

A steam power plant runs water around four steps: the pump raises boiling water from the
condenser to the boiler pressure, the boiler turns it into steam, the turbine expands the steam
down to wet steam, and the condenser turns it back into boiling water. A `rankine-cycle`
certificate gives the boiler `pressure` (MPa), the `steamTemperature` at the turbine inlet, the
`condenserTemperature` and the `feedTemperature` after the pump (K), the `dryness` at the turbine
outlet, the `flow` (kg/s), and what it claims: `minPower` (kW) and `minEfficiency` (a fraction).

**What it proves**: with the enthalpies of IAPWS-IF97 (exact bounds for wet steam), the net
power (turbine minus pump) is at least `minPower`, and the net power over the heat given to the
water is at least `minEfficiency`; the entropy does not fall in the turbine nor in the pump, so
real machines can give these states without exchanging heat; and the energy balance closes (net
power = heat in − heat out).

**What it does not prove**: that the states are those of the plant (they come from measurement
or another program), anything about pressure drops, heat losses, auxiliaries, or the fuel burnt
(the efficiency is over the heat given to the water). The condenser outlet is boiling water,
without subcooling. A refusal names the step that fails, or the power or efficiency that can be
proved.

Schema: [`schemas/rankine-cycle.schema.json`](../../schemas/rankine-cycle.schema.json);
authoritative definitions: `Englib/Mechanical/Thermal/Rankine.lean`, `Englib/Core/Water.lean`,
`Englib/Cert/Mechanical/Thermal/Rankine.lean`.

<!-- validity -->
**Range of validity** (`rankine-cycle`). The numbers `pressure`, `steamTemperature`, `condenserTemperature` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
