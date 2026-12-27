# Cut-off grade certificates

| `kind` | Claim |
|---|---|
| `"cutoff-grade"` | rock of a grade pays for its processing, and so at any higher metal price |

A `cutoff-grade` certificate claims that rock of a given grade pays for its processing, and so at
any higher metal price (`Englib.Resources.Mining.Cutoff`): it pays exactly from the cut-off grade `C
/ (P r)`, for the cost `C` per tonne, the price `P` per unit of metal and the recovery `r`. Units:
currency per tonne, currency per unit of metal, a fraction, units of metal per tonne.

**What it does not prove**: processing cost only: mining, royalties and capital are not counted; the
grade and recovery are those of the material delivered to the plant.

**Inputs refused**: `recovery` outside 0 to 1 (write 90% as `0.9`).

Schema: [`schemas/cutoff-grade.schema.json`](../../schemas/cutoff-grade.schema.json);
authoritative definitions: `Englib/Resources/Mining/Cutoff.lean`,
`Englib/Cert/Resources/CutoffGrade.lean`.
