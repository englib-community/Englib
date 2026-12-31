# Road power certificates

| `kind` | Claim |
|---|---|
| `"road-power"` | a vehicle holds a speed on a level road with the power available at its wheels |

On a level road a vehicle of mass `m` overcomes the rolling resistance `f m g` and the air drag
`q v²`, with `q = ½ ρ C_d A` (`Englib.Automotive.RoadLoad`); at the speed `v` this takes the power
`(f m g + q v²) v`. The certificate claims that this is at most the power available at the
wheels; the check is exact, and the theorem covers every lower speed (`RoadLoad.power_mono`).

**What it does not prove**: a level road, no wind, constant speed (no acceleration, no climbing;
for a grade see `grade`); the coefficients, from coast-down tests; the power at the wheels,
after the losses of the drive train.

Schema: [`schemas/road-power.schema.json`](../../schemas/road-power.schema.json);
authoritative definitions: `Englib/Automotive/RoadLoad.lean`, `Englib/Cert/Automotive/RoadLoad.lean`.

<!-- validity -->
**Range of validity** (`road-power`). The numbers `rolling`, `drag`, `speed` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
