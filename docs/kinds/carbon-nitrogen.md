# Compost blend ratio certificates

| `kind` | Claim |
|---|---|
| `"carbon-nitrogen"` | a blend of two compost materials has a carbon to nitrogen ratio in a range |

A `carbon-nitrogen` certificate claims that a blend of two compost materials has a carbon to
nitrogen ratio within a range (`Englib.Environmental.CarbonNitrogen`): the ratio of the blend's
totals, never above the higher of the two materials' ratios. Units: one mass unit; contents as
fractions of dry mass.

**What it does not prove**: totals on a dry basis; the range aimed at comes from the composting
method used.

Schema: [`schemas/carbon-nitrogen.schema.json`](../../schemas/carbon-nitrogen.schema.json);
authoritative definitions: `Englib/Environmental/CarbonNitrogen.lean`,
`Englib/Cert/Environmental/CarbonNitrogen.lean`.
