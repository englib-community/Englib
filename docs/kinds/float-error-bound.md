# Floating-point error bound certificates

| `kind` | Claim |
|---|---|
| `"float-error-bound"` | every run of a sum, a dot product or Horner's rule on given inputs, in an IEEE 754 binary format, is within a bound of the exact result |

A certificate of kind `float-error-bound` gives a `format` (`"binary16"`, `"binary32"` or
`"binary64"`), an `algorithm` with its inputs, and a `bound`:

| `algorithm` | Inputs | Exact result |
|---|---|---|
| `"sum"` | `terms` | `Σ tᵢ` |
| `"dot"` | `a`, `b` (the same length) | `Σ aᵢ bᵢ` |
| `"horner"` | `coefficients` (from `a₀`), `x` | `a₀ + x (a₁ + x (a₂ + …))` |

```json
{ "kind": "float-error-bound", "format": "binary64", "algorithm": "horner",
  "coefficients": [-1, 7, -21, 35, -35, 21, -7, 1], "x": 1.001, "bound": 2e-13 }
```

Schema: [`schemas/float-error-bound.schema.json`](../../schemas/float-error-bound.schema.json);
definitions: `Englib/Core/Float/Error.lean`, `Englib/Cert/Core/Float/Error.lean`.

**What it proves**: the checker evaluates the a priori bound on the rounding error of the
algorithm on these inputs (`Float.sumErrUp`, `dotErrUp`, `hornerErrUp`, rounded up at each
step) and requires it to be at most the claimed bound. The bounds are proved once
(`Float.TSum.err`, `Float.RSum.err`, `Float.Horner.err`), on the model of rounding that is
proved for rounding to nearest in the binary formats (`Float.rounds_roundRaw`): every run of the
algorithm in the format is within the claimed bound of the exact result
(`VerifiedFloatErrorBound.sum`, `.dot`, `.horner`). That holds for every order and grouping of
the sums, each product rounded or fused (a fused multiply-add), and results among the
subnormal numbers; the checker also requires that no intermediate result can overflow. It
does not run the algorithm, and needs no computed result. The Python producer computes the
same bound (`float_error_bound`).

**What it does not prove**: that the program rounds every operation to nearest in that format
(flushing subnormal numbers to zero, a wider intermediate format such as the x87 registers,
other rounding directions and approximate operations are not covered), or that it runs this
algorithm on these inputs. The inputs are taken exactly as given: when the program reads a
decimal constant into a double, the certificate must give the double (the producer writes the
exact value of each float it is given). The bound is a worst case; the actual error is
usually much smaller, and for an ill-conditioned problem (`(x − 1)⁷` near 1) the bound is
large relative to the result, as the error may be.
