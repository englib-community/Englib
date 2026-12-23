# Floating-point error bound certificates

| `kind` | Claim |
|---|---|
| `"float-error-bound"` | every run of a sum, a dot product, Horner's rule, a triangular solve, a solve by LU or L D Lᵀ factorization or by Cholesky's method, or a linear recurrence (a loop, a filter, a feedback loop) on given inputs, in an IEEE 754 binary format, is within a bound of the exact result |

A certificate of kind `float-error-bound` gives a `format` (`"binary16"`, `"binary32"` or
`"binary64"`), optionally a `rounding` direction (`"tiesToEven"`, the default, `"towardPositive"`,
`"towardNegative"` or `"towardZero"`: every operation rounds in that direction, and the bound uses
twice `u` and `eta`), an `algorithm` with its inputs, and a `bound`:

| `algorithm` | Inputs | Exact result |
|---|---|---|
| `"sum"` | `terms` | `Σ tᵢ` |
| `"dot"` | `a`, `b` (the same length) | `Σ aᵢ bᵢ` |
| `"horner"` | `coefficients` (from `a₀`), `x` | `a₀ + x (a₁ + x (a₂ + …))` |
| `"lower"` | `matrix` (square, lower triangular), `rhs` | each unknown of `L x = b` |
| `"upper"` | `matrix` (square, upper triangular), `rhs` | each unknown of `U x = b` |
| `"lu"` | `matrix` (square), `rhs` | each unknown of `A x = b` |
| `"ldlt"` | `matrix` (square, symmetric), `rhs` | each unknown of `A x = b` |
| `"cholesky"` | `matrix` (square, symmetric positive definite), `rhs` | each unknown of `A x = b` |
| `"recurrence"` | `matrix` `A`, `inputMatrix` `B`, `initial` `x₀`, `inputBound` `U`, `steps` or `stateBound`, and `contractionSteps` | each state of `x_{t+1} = A x_t + B u_t` |

For `"lower"` and `"upper"` the bound holds for every unknown, solved by forward or back
substitution: each `xᵢ = fl(fl(bᵢ − Σ lᵢⱼ xⱼ) / lᵢᵢ)` from the unknowns already computed.

```json
{ "kind": "float-error-bound", "format": "binary64", "algorithm": "horner",
  "coefficients": [-1, 7, -21, 35, -35, 21, -7, 1], "x": 1.001, "bound": 2e-13 }
```

Schema: [`schemas/float-error-bound.schema.json`](../../schemas/float-error-bound.schema.json);
definitions: `Englib/Core/Float/Error.lean`, `Englib/Cert/Core/Float/Error.lean`.

For `"lu"` the program factors `A = L U` (Doolittle: `L` with ones on its diagonal, no
pivoting), then solves `L y = b` and `U x = y`; every step is `fl(fl(b − Σ l x) / d)` in any
order of the sum. With partial pivoting, give the rows of `A` and `b` in the order of the pivots
the program chose. For `"ldlt"` the program factors `A = L D Lᵀ` (no pivoting; each `lₖₘ dₘ`
computed once), then solves `L y = b`, `D z = y` and `Lᵀ x = z`; it serves symmetric systems,
positive definite or not, and is the form of Cholesky's method without square roots. For
`"cholesky"` the program factors `A = L Lᵀ` (Cholesky's method, row by row, no pivoting: each
`lᵢⱼ = fl(fl(aᵢⱼ − Σ lᵢₘ lⱼₘ) / lⱼⱼ)` and `lᵢᵢ = fl(√fl(aᵢᵢ − Σ lᵢₘ²))`, the square root
correctly rounded), then solves `L y = b` and `Lᵀ x = y`. Its exact factors are not fractions:
the checker follows a reference computation in fractions instead, each value and each square
root rounded to about 64 bits, with a bound on the distance from every computed value to its
reference (`Float.cRun`); it requires every computed `sᵢ = fl(aᵢᵢ − Σ lᵢₘ²)` to be positive
(so a matrix that is not positive definite, or too nearly singular, is refused), and adds the
distance from the reference solution to the exact solution of `A x = b`, which it computes and
checks. The checker
follows the program step by step with the exact value of every entry and a bound on its error
(`Float.slpRun`), refuses a pivot that may be zero or too near zero, and checks that the exact
values solve `A x = b`. Its work grows like `n³` times the length of the exact fractions, which
grows with `n`: it suits small dense systems (tens of unknowns), not large or sparse ones.

For `"recurrence"` the program runs `x_{t+1} = A x_t + B u_t` from `x₀`, each component a dot
product (products rounded or fused, in any order), for any inputs with `|uⱼ| ≤ U`: an integrator, a
digital filter, a controller with its plant model, any linear loop. Rounding errors made at one step
are carried by the next ones; the bound covers all of them. With `steps`, the checker follows bounds
on the state and on its error step by step (work proportional to `steps` times the size of `A`,
nothing more), and the bound holds at every step up to `steps`. Without `steps`, the certificate
gives a `stateBound` `X`, and the claimed bound `E` must be kept by one step: from `|x̂| ≤ X` and an
error at most `E`, the next state again has `|x̂| ≤ X` and an error at most `E`; then the bound
holds at every step, for ever. That needs a loop that contracts in the given coordinates (each row
of `|A|` summing to less than one). Most loops contract only over several steps (an oscillator, a
lightly damped closed loop): then give `contractionSteps` `N` with the `stateBound`. The checker
computes `A, A², …, A^N` exactly, requires each row of `|A^N|` to sum to `q < 1`, and bounds the
error by `V / (1 − q)`, `V` the largest row of `Σ_{p<N} |Aᵖ| δ` (`δ` the rounding of one step); the
exact state is bounded the same way from `x₀` and the inputs, and with its error it must stay within
`stateBound`. Its work grows like `N n³` times the length of the exact fractions of the powers.
Otherwise give `steps`. The exact states are those of the same recurrence with the same inputs, the
coefficients taken as given.

**What it proves**: the checker evaluates the a priori bound on the rounding error of the algorithm
on these inputs (`Float.sumErrUp`, `dotErrUp`, `hornerErrUp`, `triErrUp`, `luErrUp`, `ldltErrUp`,
`cholErrUp`, `recErrUp`, `loopErrUp`, rounded up at each step) and requires it to be at most the
claimed bound. The bounds are proved once (`Float.TSum.err`, `Float.RSum.err`, `Float.Horner.err`,
`Float.triScan_spec`, `Float.slpRun_spec`, `Float.cRun_spec`, `Float.recErrUp_spec`,
`Float.loopErrUp_spec`), on the model of rounding that is proved for rounding to nearest in the
binary formats (`Float.rounds_roundRaw`; for every direction, `Float.rounds_roundDirRaw`): every run
of the algorithm in the format is within the claimed bound of the exact result
(`VerifiedFloatErrorBound.sum`, `.dot`, `.horner`, `.lower`, `.upper`, `.lu`, `.ldlt`, `.cholesky`,
`.recurrence`, `.loop`). That holds for every order and grouping of the sums, each product rounded
or fused (a fused multiply-add), and results among the subnormal numbers; the checker also requires
that no intermediate result can overflow. It does not run the algorithm, and needs no computed
result. The Python producer computes the same bound (`float_error_bound`).

**What it does not prove**: that the program rounds every operation in that direction and format
(flushing subnormal numbers to zero, a wider intermediate format such as the x87 registers, a
mixture of directions and approximate operations are not covered), or that it runs this
algorithm on these inputs. The inputs are taken exactly as given: when the program reads a
decimal constant into a double, the certificate must give the double (the producer writes the
exact value of each float it is given). The bound is a worst case; the actual error is
usually much smaller, and for an ill-conditioned problem (`(x − 1)⁷` near 1) the bound is
large relative to the result, as the error may be. For a triangular solve the bound of each
unknown is built row by row from those already computed (the residual of the row, then the
errors carried from the earlier unknowns through the absolute values of the matrix), so it
grows with the condition of the matrix; the exact result is the exact solution of the system
with the given (rounded) entries, not of a system whose entries were rounded on reading.
