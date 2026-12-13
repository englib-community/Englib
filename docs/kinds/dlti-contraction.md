# Contraction certificates

| `kind` | Claim |
|---|---|
| `"dlti-contraction"` | any two motions of a system with nonlinearities whose slopes stay within bounds approach each other, whatever the common input |

A system is **contracting** when any two of its motions under the same input approach each
other exponentially: it forgets where it started. Under a periodic input every motion then
approaches the same periodic motion; a disturbance that stops leaves no lasting trace.

A `dlti-contraction` certificate claims it for `x[k+1] = A x[k] + B φ(C x[k]) + d[k]`, for every
nonlinearity `φ` whose slopes on each channel stay in `[aᵢ, bᵢ]` (a saturation: `[0, 1]`), and
every input `d`: `V(x[k] − y[k]) ≤ ρᵏ V(x[0] − y[0])` with `V(δ) = δᵀ P δ`. The difference of two
motions is a Lur'e system whose nonlinearity lies in the sector `[aᵢ, bᵢ]`, so the certificate
is a [`dlti-sector`](dlti-sector.md) certificate with the same fields and checks; only the claim
and the evidence differ: the bounds must hold for the **slopes** of the nonlinearities (for
example for their derivatives), not only for their values.

Schema: [`schemas/dlti-contraction.schema.json`](../../schemas/dlti-contraction.schema.json);
authoritative definitions: `Englib/Control/Contraction.lean`, `Englib/Control/Sector.lean`,
`Englib/Cert/Control/Contraction.lean`.
