# Levelling loop certificates

| `kind` | Claim |
|---|---|
| `"levelling-loop"` | a loop of levelling closes within `c √L`, the tolerance of a specification |

The height steps measured around a closed loop should sum to zero; their sum is the misclosure
(`Englib.Geomatic.Levelling.misclosure`). The certificate claims that it is at most `c √L`, with
`L` the length of the loop in km and `c` the coefficient of the specification of the survey
(the check compares squares, so it is exact). The theorem also gives the steps corrected in
proportion to the lengths of the legs, which close exactly (`Levelling.adjusted_closes`).

**What it does not prove**: the coefficient comes from the specification that applies, which
the certificate carries and whoever writes it must cite; Englib does not transcribe it. A
loop that closes may still hide errors that cancel.

Schema: [`schemas/levelling-loop.schema.json`](../../schemas/levelling-loop.schema.json);
authoritative definitions: `Englib/Geomatic/Levelling.lean`,
`Englib/Cert/Geomatic/Levelling.lean`.
