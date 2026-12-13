# Validation certificates

| `kind` | Claim |
|---|---|
| `"k-eff-validation"` | a calculation is subcritical, inside the range of its benchmarks |

A `k-eff-validation` certificate gives a program, its benchmarks with their
parameters, and a calculation. Schema:
[`schemas/k-eff-validation.schema.json`](../../schemas/k-eff-validation.schema.json);
authoritative definitions: `Englib/Core/Validity.lean`,
`Englib/Resources/Nuclear/Validation.lean`,
`Englib/Cert/Resources/Nuclear/Validation.lean`.

| Field | Type | Meaning |
|---|---|---|
| `program`, `library` | strings | validated program and nuclear data, with versions |
| `benchmarks` | list of `measured`, `uncertainty`, `calculated`, `parameters` | experiments and their calculation |
| `application` | `program`, `library`, `parameters`, `calculated`, `uncertainty`, `margin` | the calculation to accept |

**Range.** It is computed from the benchmarks: every parameter of the
application must lie between two of them, and no parameter may be left out.
Another program or library is refused. **Out of range there is no proof.**

**What it proves** (`VerifiedValidation.keffTrue_lt_one`): the real `k` is below `1`, if evidence
shows that in range the code errs no more than on the benchmarks.

**Limits.** One parameter at a time: unusual combinations and gaps between
benchmarks are not detected. Unrecorded parameters cannot be checked.

**Error messages**: shape errors, `out of range: …`, `uncertainty is less than the worst
bias …`, `k with uncertainty is not below 1 …`.
