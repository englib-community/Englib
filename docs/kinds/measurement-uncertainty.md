# Measurement uncertainty certificates

| `kind` | Claim |
|---|---|
| `"measurement-uncertainty"` | the combined standard uncertainty of a measurement result is at most the one claimed, from the standard uncertainties of its inputs |

A measurement result `y = f(x₁, …, xₙ)` is computed from inputs, each known by an `estimate`, a
standard `uncertainty` and a range `[lo, hi]` it cannot leave (for example the limits of a
rectangular distribution, or what the instrument can show). The `formula` is the measurement
model, written as for [`robust`](robust.md). The certificate claims a combined standard
`uncertainty` for the result.

The GUM (JCGM 100:2008, 5.1.2, Equation 10) combines `u_c² = Σ cᵢ² uᵢ²` with the sensitivity
coefficients `cᵢ = ∂f/∂xᵢ` at the estimates, for independent inputs; it notes that this is a
first-order approximation, and 5.2.2 (Equation 13) adds the terms of correlated inputs. The
checker proves one of two statements, with no approximation:

- **any correlation** (default): with `Lᵢ` the largest slope of `f` in input `i` over the ranges
  (computed exactly by `Formula.slope`), the mean square deviation of the result from `f(x̂)` is
  at most `(Σ Lᵢ uᵢ)²`, and the claim must be at least `Σ Lᵢ uᵢ`. This holds whatever the
  correlations, and however far from linear the model is over the ranges.
- **independent inputs** (`"independent": true`): the model must be linear over the ranges
  (every slope range a single number `cᵢ`); then the variance of the result is at most
  `Σ cᵢ² uᵢ²`, the GUM formula exactly, and the claim must be at least its square root.

**What it does not prove**: that each input's standard uncertainty and range are right
(calibration certificates, repeated readings, instrument limits), that the inputs are independent
when that is declared, or that the model describes the measurement. For a rectangular
distribution of half-width `a`, GUM 4.3.7 gives `u = a/√3`; write a rational value at least that
large. The result is a standard uncertainty: an expanded uncertainty and its coverage
probability need assumptions about distributions that are not checked.

Schema: [`schemas/measurement-uncertainty.schema.json`](../../schemas/measurement-uncertainty.schema.json);
authoritative definitions: `Englib/Core/Formula/Uncertainty.lean`,
`Englib/Cert/Core/Formula/Uncertainty.lean`.

**Inputs refused**: a formula with no value at some point of the input ranges (a division by 0, a
logarithm of a negative number, a table read outside its points: `VerifiedUncertainty.defined`), or
with an input that is not in the list.
