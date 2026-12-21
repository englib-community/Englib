# Failure tolerance (k failures of a network) certificates

| `kind` | Claim |
|---|---|
| `"failure-tolerance"` | a network keeps a source and a target connected after any `failures` failed links (or parts) |

A `failure-tolerance` certificate gives the network (`parts`, `links` between two part names,
both ways), the `source` and `target`, what fails (`of`: `"links"` or `"parts"`, never the
source or target), the `failures` claimed, `routes` (lists of part names from the source to the
target) and, optionally, a `cut`: link indices from 0 (`"links"`) or part names (`"parts"`).
Schema: [`schemas/failure-tolerance.schema.json`](../../schemas/failure-tolerance.schema.json);
definitions: `Englib/Practice/FailureTolerance.lean`,
`Englib/Cert/Practice/FailureTolerance.lean`.

**What it proves**: the routes go from the source to the target through links of the network
and share no link (no part between their ends), and there is one more route than failures, so
any `failures` failed links (parts) leave a route that uses none of them
(`VerifiedFailureTolerance.survives_links`, `survives_parts`). With a cut, every route from the
source to the target uses a link (part) of the cut, so losing it separates them
(`cut_links`, `cut_parts`); a cut of `failures + 1` elements shows that the tolerance claimed is
exact. By Menger's theorem such routes and such a cut always exist; the producer finds them by
a maximum flow.

Not checked: that the network lists every link and part that matters; that the route left
carries the whole demand (cable ratings, pipe sizes); failures with a common cause (one fire,
one trench, one supplier), which must be modelled as one part; cascades, where a failure
overloads what is left (see the roadmap).
