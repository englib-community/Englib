# Normalized equations: the same equation in dimensionless form

| `kind` | Claim |
|---|---|
| `"normalized-equation"` | the equation holds exactly when its normalized form does, and every normalized coefficient is a number times a dimensionless group of the references |

Writing an equation in dimensionless form (nondimensionalization) divides out the units and
shows the dimensionless numbers that govern it: `m a + c v + k x = F` becomes `â + 2ζ v̂ + x̂ =
F̂` once time is measured in `√(m/k)` and the equation divided by `k X`. Done by hand, the
algebra is a common source of slips. The certificate gives:

* the `quantities` of the equation with their units, and the `references` (reference quantities)
  with theirs;
* the `scales`: each quantity's scale as a product of integer powers of the references
  (`{"v": {"X": 1, "T": -1}}`); the checker requires the scale to be in the quantity's unit
  exactly (same dimension and same size), so that the scaled value is a pure number;
* the `terms` of `Σ terms = 0`, each a `coefficient` and integer powers of the quantities
  (`factors`), and the `reference` scale the equation is divided by (a number times powers of
  the references);
* the `normalized` coefficient of each term: a number and a `group` of the references.

The checker computes each normalized coefficient exactly (the term's coefficient over the
reference's; the term's scales over the reference scale) and checks that its group is a pure
number (dimensionless and of size 1).

What is proved (`VerifiedNormalizedEquation.normalized_iff`): for any positive values of the
references, writing each quantity as its scale times a dimensionless value, the equation holds
exactly when its normalized form does (`lhs_eq`: it is the reference scale times the normalized
form). What is not: that the equation itself is right (see
[`unit-consistency`](unit-consistency.md)), and for derivatives written as quantities, that
their scales follow the chain rule (`∂u/∂x` scales as `U/L`). Integer powers only: a scale such
as `√(m/k)` is a reference of its own (`T`), and its group (`m / (k T²)`) appears in the
normalized equation as a dimensionless number.

The Python producer is `normalized_equation_certificate`.

**Inputs refused**: an equation with no term.
