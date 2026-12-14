# Trilateration certificates

| `kind` | Claim |
|---|---|
| `"trilateration"` | a point is fixed by its distances to three stations not in line: it has the squared distances given and no other point has them |

A `trilateration` certificate claims that a point is fixed by its distances to three known stations
that are not in line: the point given has exactly the squared distances given, and no other point of
the plane has them (`Englib.Geomatic.Position`). Units: one length unit for the coordinates; its
square for the squared distances.

**What it does not prove**: exact distances in a plane. With measurement errors the distances
disagree slightly, and a least-squares fit with its own checks is needed; slope distances must be
reduced to horizontal ones first.

Schema: [`schemas/trilateration.schema.json`](../../schemas/trilateration.schema.json);
authoritative definitions: `Englib/Geomatic/Position.lean`,
`Englib/Cert/Geomatic/Trilateration.lean`.
