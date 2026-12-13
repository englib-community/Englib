# Stagnation temperature certificates

| `kind` | Claim |
|---|---|
| `"stagnation-temperature"` | the air stopped on the nose of a vehicle stays at or below a temperature, at every Mach number up to the one given |

Air brought to rest on the nose or a leading edge of a vehicle flying at Mach `M` in air at `T`
(K) reaches `T₀ = T (1 + (γ − 1) M² / 2)` (`Englib.Aerospace.Stagnation.temp`). The certificate
claims that `T₀` is at most `maxTemperature` (K) at the highest Mach number; the check is exact,
and the theorem covers every lower Mach number too.

**What it does not prove**: a perfect gas with constant `γ` (at very high speeds the air
dissociates and `γ` changes; `Englib.Core.Gas` has heat capacities that change with
temperature); that the skin reaches at most `T₀` (a wall that loses no heat by radiation or
conduction reaches a little less, by its recovery factor); the temperature limit of the
material, which comes from its data.

Schema: [`schemas/stagnation-temperature.schema.json`](../../schemas/stagnation-temperature.schema.json);
authoritative definitions: `Englib/Aerospace/Stagnation.lean`,
`Englib/Cert/Aerospace/Stagnation.lean`.
