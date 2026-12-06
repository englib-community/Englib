# Daily usage

Compute as usual, with numpy, scipy, MATLAB or Octave. Then check the result in one line.
Englib proves the claim again with exact fractions in Lean, or says why it cannot.

You need Englib built once (`lake exe cache get && lake build`), and Python 3 with numpy and
scipy.

## Python

```python
import numpy as np
import englib            # pip install ./python, or put python/ on the path

u = np.linalg.solve(K, f)
englib.solve(K, f, u, limit=0.018)       # proved, or raises englib.NotProven
```

| You computed | One line to check it | What is proved |
|---|---|---|
| `np.linalg.solve(K, f)` | `englib.solve(K, f, u, limit=m)` | `u` is close to the exact solution; every `\|u_i\| ≤ m` |
| `scipy.linalg.eigh(K, M)` | `englib.frequencies(K, M, above=2, avoid=[(4.5, 5.5)])` | where the first frequencies are (Hz); all above 2 Hz; none in the band |
| a buckling analysis | `englib.buckling(K, KG, factor=2.5)` | stable for every load factor up to 2.5; where the buckling factors are |
| a design formula | `englib.within(f, w=(20e3, 25e3), L=(5.8, 6.2), high=235e6)` | the limit holds for **every** input in the ranges |
| `scipy.optimize.brentq` | `englib.root(g, x, unique=True, **other_inputs)` | the equation has a solution within 1e-6 of `x`, and only one there |
| `scipy.optimize.linprog` | `englib.linprog(c, A_ub, b_ub, A_eq, b_eq)` | the plan meets every constraint and no plan is cheaper |
| `scipy.integrate.solve_ivp` | `englib.ivp(rhs, sol, high=[1.5], q=0.05)` | the true solution stays near the computed path, and below 1.5 |

Each check returns a `Proof`: `ok`, `summary` (what was proved), `error` (why not), `evidence`
(what you must still check by other means) and `value`. In a notebook it shows as a short
report. `proof.save("frame.json")` keeps the certificate with your calculation file: anyone can
check it again with `scripts/englib-check`.

**Failing checks.** By default a check that fails raises `englib.NotProven`, so a script stops
at the first problem. Pass `strict=False` to get the `Proof` back instead.

### A design formula as a decorator

```python
@englib.robust(w=(20e3, 25e3), L=(5.8, 6.2), high=235e6)
def stress(w, L):
    """Bending stress (Pa) of an IPE 300 beam, uniform load w (N/m), span L (m)."""
    return w * L**2 / 8 / 557e-6

stress(22e3, 6.0)    # 177.7e6: still a plain function
stress.check()       # proved for the whole ranges, or raises englib.NotProven
```

Write the formula with `+ - * / **` and numpy functions (`np.sqrt`, `np.exp`, `np.log10`, ...),
without `if`, `min` or `max`: Englib reads the formula once and bounds it over the whole ranges.

### Many checks at once

```python
with englib.checks() as block:      # one run of the checker for all of them
    englib.solve(K, f, u, limit=0.018)
    stress.check()
print(block)                        # one line per check; raises at the end if one failed
```

### Numbers

A float counts as the decimal it prints as: `0.1` is exactly 1/10. A `Fraction` or an `int` is
exact. So the certificate is about the numbers you see.

## MATLAB and Octave

Add `matlab/` to the path. The functions have the same names, with name–value options:

```matlab
addpath('/path/to/Englib/matlab')
u = K \ f;
englib.solve(K, f, u, 'limit', 0.018)
englib.frequencies(K, M, 'above', 2, 'avoid', [4.5 5.5])
englib.within('w*L^2/8/557e-6', struct('w', [20e3 25e3], 'L', [5.8 6.2]), 'high', 235e6)
englib.root(colebrook, 'lam', fzero(g, [0.005 0.1]), pipe, 'unique', true)
englib.linprog(c, A, b, Aeq, beq)
[t, h] = ode45(rhs, 0:5:600, 0.2);
englib.ivp('(q - 0.01*sqrt(2*9.81*h))/2', 'h', t, h, 'high', 1.5, ...
           'parameters', struct('q', 0.05))
```

A check that fails stops with the error `englib:NotProven`; add `'strict', false` to get the
answer as a struct (`ok`, `what`, `summary`, `error`, `evidence`, `value`). Formulas are text:
`+ - * / ^` (also `.* ./ .^`), `pi`, `sqrt`, `exp`, `log`, `log10`, `sin`, `cos`, `tan`, `atan`,
`asin`, `acos`.

The functions call `python3 -m englib`, so Python with numpy and scipy must be installed (set
`ENGLIB_PYTHON` to use another Python). They run in Octave 7 or later and in MATLAB R2016b or
later. CI runs the Octave example; MATLAB itself is not tested.

## Mathematica

```mathematica
Get["/path/to/Englib/mathematica/Englib.wl"]
EnglibSolve[K, f, LinearSolve[N[K], N[f]], "Limit" -> 18/1000]
EnglibWithin[w L^2/8/(557*10^-6), {{w, 20000, 25000}, {L, 58/10, 62/10}}, "High" -> 235*10^6]
EnglibRoot[1/Sqrt[x] - 2, {x, 1/4}, "Unique" -> True]
```

Exact numbers stay exact. The answer is a `Success` or a `Failure` object. This package is
**not tested**: Englib's CI has no Mathematica. Reports and fixes are welcome.

## Any other program

Send a JSON request to `python3 -m englib`; it answers in JSON, with exit status 0 (proved),
1 (not proved) or 2 (a wrong request):

```bash
echo '{"check": "within", "args": {"formula": "w*L^2/8/557e-6",
       "ranges": {"w": ["20e3", "25e3"], "L": ["5.8", "6.2"]}, "high": "235e6"}}' \
  | python3 -m englib
```

For the other kinds of certificate (trusses, reactors, power grids, plates, ...), write the
certificate yourself: see the [certificate format](certificate-format.md) and the producers in
`python/englib_cert`.

## Worked examples

Each has a case that is proved and a case that is refused, and why:

* `examples/python/daily_usage.py` — a frame under wind, its frequencies, a steel beam, pipe
  friction, power dispatch, a water tank.
* `examples/python/Englib_daily_usage.ipynb` — the same in a notebook.
* `examples/matlab/daily_usage.m` — the same in MATLAB or Octave.

## What a proof means

A proof covers the stated model and numbers. It does not say that the model fits the real
structure, or that the structure is safe. Each proof lists what it still needs (`evidence`):
for example, that `K` and `M` are the right model, or that the input ranges cover the real
values.
