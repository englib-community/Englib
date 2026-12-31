# Voyage fuel certificates

| `kind` | Claim |
|---|---|
| `"voyage-fuel"` | a ship has enough fuel for a voyage at a given speed, and at any lower one (cube law) |

A ship burns about `k V³` per hour at the speed `V` (the cube law, with `k` fitted to the ship),
so a voyage of length `d` uses `k V² d` (`Englib.Maritime.SlowSteaming.trip_eq`). The certificate
claims that this is at most the fuel on board after the reserve; the check is exact, and the
theorem covers every lower speed (`SlowSteaming.trip_mono`). A refusal gives the fuel at 90% of
the speed.

**What it does not prove**: the cube law holds near the design speed; `k` changes with draught,
fouling and weather; currents change the distance through the water; the reserve is the
operator's choice.

Schema: [`schemas/voyage-fuel.schema.json`](../../schemas/voyage-fuel.schema.json);
authoritative definitions: `Englib/Maritime/SlowSteaming.lean`,
`Englib/Cert/Maritime/SlowSteaming.lean`.

<!-- validity -->
**Range of validity** (`voyage-fuel`). The numbers `coefficient`, `speed` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
