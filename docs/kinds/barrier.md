# Barrier certificates

| `kind` | Claim |
|---|---|
| `"barrier"` | a polynomial system that starts in given sets never enters given unsafe sets |

Simulation can only show the runs that were tried. A barrier function shows all of them at once: a
polynomial `B` that is at most 0 where the motion may start, above 0 where it must never be, and
that cannot grow from 0 or below. The system is `ẋ = f(x)`, or `x[k+1] = f(x[k])` with
`"discrete": true`. A set is `{x | g(x) ≥ 0 for every g}`.

With every `s` and `σ` a sum of squares `zᵀ L diag(D) Lᵀ z`, `D ≥ 0`:

* on each initial set, `−B − Σ s g = σ`, so `B ≤ 0` there;
* on each unsafe set, `B − ε − Σ s g = σ`, so `B ≥ ε > 0` there;
* everywhere, `λB − ∇B·f = σ`, or `λB(x) − B(f(x)) = σ` with `λ ≥ 0` in discrete time.

Fields: `f`, `B`, `lambda`, `epsilon`, `initial` and `unsafeSets` (each a list of sets with `g`,
`multipliers` and `gram`) and `decrease`. Schema:
[`schemas/barrier.schema.json`](../../schemas/barrier.schema.json). The checker compares the
polynomials coefficient by coefficient and proves that no motion from an initial set is ever in an
unsafe set (`Cert.VerifiedBarrier.safe`, `.safe_step`). Verdict: `never-reached`.

Python: `barrier_certificate(f, initial, unsafe, degree=2, discrete=False)` searches `B` and the
sums of squares (a small semidefinite program, no outside solver) and tries several `λ`.

**What it does not cover.** That the polynomials describe the real system; disturbances and inputs;
the values between two steps in discrete time. The last condition holds everywhere, so a system
that is safe only thanks to what it does inside a region may have no certificate here. Not finding
one does not show that the unsafe set is reached.

The idea: S. Prajna and A. Jadbabaie, *Safety verification of hybrid systems using barrier
certificates*, HSCC 2004; the rate `λ`: H. Kong, F. He, X. Song, W. Hung and M. Gu,
*Exponential-condition-based barrier certificate generation for safety verification of hybrid
systems*, CAV 2013.
