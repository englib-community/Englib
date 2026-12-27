# Fuel CO₂ cap certificates

| `kind` | Claim |
|---|---|
| `"fuel-co2"` | burning a mass of fuel emits at most a cap of CO₂, and so does burning less |

A `fuel-co2` certificate claims that burning a mass of fuel emits at most a cap of CO₂, and so does
burning less (`Englib.Environmental.Combustion`): all the carbon becomes CO₂, so the emission is `m
c M_CO₂ / M_C`. The molar masses are inputs, with their source. Units: one mass unit for the fuel
and the cap; the carbon share is a fraction; g/mol for both molar masses.

**What it does not prove**: all the carbon is taken to become CO₂: unburnt carbon and CO lower the
figure, and other greenhouse gases are not counted. The carbon share of the fuel and the molar
masses are inputs; the cap comes from the permit or rule that applies.

**Inputs refused**: a negative `fuel`.

Schema: [`schemas/fuel-co2.schema.json`](../../schemas/fuel-co2.schema.json);
authoritative definitions: `Englib/Environmental/Combustion.lean`,
`Englib/Cert/Environmental/FuelCo2.lean`.
