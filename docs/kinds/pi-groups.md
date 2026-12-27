# Dimensionless groups: a complete set (Buckingham's Π theorem)

| `kind` | Claim |
|---|---|
| `"pi-groups"` | the groups are dimensionless, independent and complete: any relation between the quantities that does not depend on the units is a relation between the groups; given values put each bounded group in its range |

A physical law does not depend on the units it is written in. Buckingham's Π theorem turns this
into a reduction: if `n` quantities involve `r` independent dimensions, the law is a relation
between `n − r` dimensionless groups (E. Buckingham, "On physically similar systems;
illustrations of the use of dimensional equations", *Physical Review* 4, 345–376, 1914,
<https://doi.org/10.1103/PhysRev.4.345>). Choosing the groups is the engineer's work; the
checker proves that the choice is right:

* every group is dimensionless (the exponents of its quantities cancel every base dimension);
* the groups are independent (no product of powers of them is 1);
* the set is complete: every dimensionless product of powers of the quantities is a product of
  powers of the groups.

The certificate gives the `quantities` with their units (as in
[`unit-consistency`](unit-consistency.md): SI symbols, `bases` and `units` declared by the
certificate) and the `groups`, each a `name` and its `exponents` (`{"quantity": exponent}`,
exact fractions, 0 for a quantity left out). The checker finds the repeating quantities (the
first dimensionally independent ones) or takes them from `repeating`, and computes exactly the
inverses that prove the claims; only the identities they satisfy are trusted
(`Dimensional.PiSet.okB`).

With `values` (`{"quantity": value}`, each in its quantity's unit, positive) and `bounds`
(`{"group", "lower", "upper"}`, limits optional and at least 0), the checker proves each group's
value within its range, exactly (each group to the power that clears the denominators of its
exponents is a rational number): a Reynolds number in the range where a published drag curve
applies, a Mach number below the one where compressibility matters.

What is proved (`Englib.Cert.Core.Dimensional.Meaning`): `VerifiedPiGroups.complete`,
`VerifiedPiGroups.independent`, `VerifiedPiGroups.pi_theorem` (any function of the positive
values of the quantities that is unchanged when every base unit is scaled by a positive factor
is a function of the groups' values) and `VerifiedPiGroups.bounds_hold`. What is not: that the
list of quantities is right. The theorem says nothing about a quantity left out; that the
phenomenon depends on these quantities and no others is evidence.

The Python producer `pi_groups` finds a complete set with integer exponents;
`pi_groups_certificate` writes the certificate.

**Inputs refused**: no quantity.
