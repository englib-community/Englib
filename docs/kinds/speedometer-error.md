# Speedometer error certificates

| `kind` | Claim |
|---|---|
| `"speedometer-error"` | with tyres of another diameter, the true speed stays at most a limit whenever the speedometer shows at most a speed |

A `speedometer-error` certificate claims that, with tyres of another diameter than the ones the
speedometer was set for, the true speed stays at most a limit whenever the speedometer shows at most
a given speed (`Englib.Automotive.Tyre`): the true speed is `v D' / D`. `Tyre.diameter` gives the
diameter from the marking (`205/55 R16`). Units: one speed unit; one length unit for both diameters.

**What it does not prove**: the diameters of new tyres at the right pressure (`Tyre.diameter`
computes it from the marking); worn tyres are smaller. Whether the speedometer meets the rules on
its tolerance is another check.

Schema: [`schemas/speedometer-error.schema.json`](../../schemas/speedometer-error.schema.json);
authoritative definitions: `Englib/Automotive/Tyre.lean`,
`Englib/Cert/Automotive/Speedometer.lean`.
