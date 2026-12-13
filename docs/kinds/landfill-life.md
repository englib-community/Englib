# Landfill life certificates

| `kind` | Claim |
|---|---|
| `"landfill-life"` | a landfill lasts at least a given number of years, with a share recycled or any larger one |

A landfill of volume `V`, filled at the compacted density `ρ` with `W` tonnes of waste a year of
which a share `r` is recycled, is full after `V ρ / (W (1 − r))` years
(`Englib.Environmental.Landfill`). The certificate claims at least `minYears`; the check is exact,
and the theorem covers every larger share recycled (`Landfill.life_mono`). A refusal gives the
share that would make it last that long.

**What it does not prove**: a constant waste flow and density; cover soil and settlement are not
included.

Schema: [`schemas/landfill-life.schema.json`](../../schemas/landfill-life.schema.json);
authoritative definitions: `Englib/Environmental/Landfill.lean`,
`Englib/Cert/Environmental/Landfill.lean`.
