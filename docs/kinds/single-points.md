# Single-point certificates

| `kind` | Claim |
|---|---|
| `"single-points"` | names every single point of failure in a network, exactly |

A network of parts joined by links: cables, pipes, switches, pumps. A *single point of failure*
is a part that, if it fails alone, cuts the `target` off from the `source`.

A `single-points` certificate gives `parts` (names), `links` (pairs of names; they work both
ways), `source` and `target`. To check a cable or pipe too, list it as a part between its two
ends. `redundant` (optional): refuse if there is any single point of failure.

**What it proves.** The list of single points is exact:
- every route from the source to the target passes through each part named
  (`VerifiedSinglePoints.cut`);
- every other part has a way around it (`VerifiedSinglePoints.avoid`).

**Report.**
- A pass names the single points: `2 single points of failure between "grid" and "pump":
  "panel", "cable 3"`. Or it says there are none.
- With `redundant`, a refusal names them and suggests a link around each, between the parts
  just before and after it on a route.
- If no route joins the source and the target at all, it says so.

**Size.** The check stays fast on large networks: 30,000 parts in a few seconds. It never
compares every pair of parts.

Schema: [`schemas/single-points.schema.json`](../../schemas/single-points.schema.json);
definitions: `Englib/Practice/SinglePoints.lean`, `Englib/Cert/Practice/SinglePoints.lean`.
