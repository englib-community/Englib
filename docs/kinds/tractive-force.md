# Tractive force certificates

| `kind` | Claim |
|---|---|
| `"tractive-force"` | an engine torque through a gear ratio pushes the vehicle with at least a force at the wheels, and so with any higher ratio |

A `tractive-force` certificate claims that an engine or motor torque, through an overall gear ratio
and a driveline efficiency, pushes a vehicle with at least a given force at the wheels, and so in
every lower gear (`Englib.Automotive.Gearing`): the force is `T G η / r`. Units: N·m, the ratio and
the efficiency have none, m, N.

**What it does not prove**: the torque available at the engine speed of use is an input; grip limits
the force the tyres can pass to the road, and that is another check.

Schema: [`schemas/tractive-force.schema.json`](../../schemas/tractive-force.schema.json);
authoritative definitions: `Englib/Automotive/Gearing.lean`,
`Englib/Cert/Automotive/Tractive.lean`.

<!-- validity -->
**Range of validity** (`tractive-force`). The numbers `efficiency`, `ratio` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
