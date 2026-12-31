# Battery pack certificates

| `kind` | Claim |
|---|---|
| `"battery-pack"` | a battery pack holds at least an energy and runs at least a time at a current |

A `battery-pack` certificate claims that a pack of `s` cells in series and `p` strings in parallel
holds at least an energy and runs at least a time at a current (`Englib.Chemical.BatteryPack`): the
energy is `s v · p c`, and the time `p c / I`. Units: V, Ah, A, Wh, hours.

**What it does not prove**: nominal voltage and capacity, which fall with current, temperature and
age; balanced cells; the usable share of the capacity is another check.

Schema: [`schemas/battery-pack.schema.json`](../../schemas/battery-pack.schema.json);
authoritative definitions: `Englib/Chemical/BatteryPack.lean`,
`Englib/Cert/Chemical/BatteryPack.lean`.

<!-- validity -->
**Range of validity** (`battery-pack`). The numbers `current` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
