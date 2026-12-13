# Bragg mirror certificates

| `kind` | Claim |
|---|---|
| `"bragg"` | every layer of a mirror is a quarter-wave layer |

A `bragg` certificate gives the design `wavelength` (nm), and one `index` and one `thickness` (nm) per layer. Schema:
[`schemas/bragg.schema.json`](../../schemas/bragg.schema.json).

**What it proves**: each thickness is exactly `w / (4 n)`, so each optical thickness is `w / 4`.
