# Aerial photo overlap certificates

| `kind` | Claim |
|---|---|
| `"photo-overlap"` | aerial photographs overlap forward by at least a share, and so when flown higher |

A `photo-overlap` certificate claims that aerial photographs overlap forward by at least a share,
and so when flown higher (`Englib.Geomatic.Overlap`): `1 − B f / (s H)`. Units: m, mm (image side
and focal length in the same unit).

**What it does not prove**: vertical photographs over flat ground; the overlap required comes from
the mapping specification.

Schema: [`schemas/photo-overlap.schema.json`](../../schemas/photo-overlap.schema.json);
authoritative definitions: `Englib/Geomatic/Overlap.lean`,
`Englib/Cert/Geomatic/PhotoOverlap.lean`.
