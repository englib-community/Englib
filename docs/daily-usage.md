# Daily usage

You do your calculation as usual, in Python, MATLAB or Octave. Then one more line asks Englib to
check it. Englib works the claim out again with exact fractions and a proof in Lean. It answers
**proved**, or **not proved** with the reason and often a fix.

You need Python 3 with numpy and scipy, and the checker: either the compiled one,
`pip install "englib-cert[numpy,check]"` (nothing else to install), or Englib built once
(`lake exe cache get && lake build`). The data on this page are invented but typical.

## A claim beside your function

The shortest useful example: say what must be true, above the function that computes it.

```python
import englib

@englib.proved(w=(20e3, 25e3), L=(5.8, 6.2), ensures=lambda s: s <= 235e6)
def stress(w, L):
    """Bending stress (Pa) of a beam: w L² / 8 / W, with W = 557 cm³."""
    return w * L**2 / 8 / 557e-6

stress(22e3, 6.0)       # 177.7e6: the result, as before
stress(22e3, 6.5)       # raises englib.OutsideProof
```

```text
OutsideProof: L = 6.5 is outside the proved range, 5.8 to 6.2: nothing is proved for this call
```

`w` and `L` have a range each, and `ensures` is the claim about the result `s`. The **first call** proves the claim
for every load and every span in the ranges, and stores the proof in the folder `englib_proofs`. **Nothing else
happens when it is proved.** Each later call only checks that its inputs are in the ranges.

If the claim is false, you get the inputs that break it. Here the spans go up to 6.6 m:

```text
Disproved: claims_beside_code.longer: result <= 235000000, for w from 20000 to 25000, L from 5.8 to 6.6: at w = 25000,
L = 6.6 the result is 244390000. A fix that passes the check: keep L at 6.471 or less (now up to 6.6).
```

### Ask once, without a decorator

`englib.prove` answers one question now. It stores nothing and guards no calls:

```python
p = englib.prove(stress, lambda s: s >= 0, w=(20e3, 25e3), L=(5.8, 6.2))     # a Proof, or it raises
```

### The same for a neural network

`englib.network` takes the layers (weights and biases, with a ReLU between them), the path of an ONNX file, or a
PyTorch `Sequential`. This one watches a pump:

```python
monitor = englib.network(layers, inputs=["flow", "vibration"], outputs=["normal", "alarm"])

@englib.proved(flow=(0, 1), vibration=(0, 0.3), ensures=lambda y: y.normal > y.alarm)
def answer(flow, vibration):
    return monitor(flow, vibration)

answer(0.5, 0.2).largest        # "normal"
```

The claim is about the network **as it runs**, with the rounding of its number format. If you train it again, the old
proof is not used: the call raises `StaleProof` until you read the network again and prove the claim again.

The function must return the output of the network as it is. The network must get the inputs as they are. Anything
else would not be what was proved, and raises an exception.

### What a formula may contain

`+ - * / **`, numbers, `min`, `max`, `abs`, and numpy functions: `np.sqrt`, `np.exp`, `np.log`, `np.sin`,
`np.clip`, `np.hypot`, … Use these in place of those of `math`, which take only one number at a time.

So a limited command can be written as usual:

```python
def command(error, speed):
    return np.clip(3 * error - 0.5 * speed, -2, 2)

englib.prove(command, lambda u: abs(u) <= 2, error=(-5, 5), speed=(-10, 10))
```

The formula needs a value everywhere in the ranges. If a divisor can be 0, or a square root can be taken of a
negative number, you get an error that says where.

**`if`.** Englib reads the function once, for whole ranges. So a comparison in it must have *the same
answer for every input in the ranges*. With spans from 5.8 to 6.2 m, `if L > 5:` is fine, and `if L > 6:` is not. Then
you get an error that names the line:

```text
TypeError: beam.stress: Englib cannot read this function (beam.py, line 7: `if L > 6:`): L > 6 does not have one
answer for all inputs in the ranges, or Englib cannot see it. State one claim for each side, with ranges on which
the answer stays the same
```

`min` and `max` do not need this: they work for all ranges. Only in a function that your function calls, write
`np.minimum(a, b)` and `np.maximum(a, b)`.

### Inputs

| Your inputs | How to write the range, and the call |
|---|---|
| a number | `L=(5.8, 6.2)`; one number, `L=6`, if it does not change |
| a parameter with a default, `k=1.5` | nothing: it stays at this number |
| numpy arrays, columns of a pandas table | the range of one number. Call `stress(df.w, df.L)`, or `stress(**df)` when the names agree |
| a dictionary | `beam={"w": (20e3, 25e3), "L": (5.8, 6.2)}`; in the function, `beam["w"]` |
| a dataclass | an object with ranges in its fields, `beam=Beam(w=(20e3, 25e3), L=(5.8, 6.2))` |
| a method | leave out `self`. Each object has its own numbers, so it has its own proof |
| a vector, for a network | a pair of vectors, or `englib.around(point, 0.1)` |

A call with columns is checked as a whole. The exception names the first row that is outside, by its label in the
table:

```text
OutsideProof: L = 6.5 in row 'B2' is outside the proved range, 5.8 to 6.2 (1 of 2 are outside): nothing is proved for
this call
```

If you like type annotations, a range can stand there instead: `L: Annotated[float, englib.Range(5.8, 6.2)]`. This
also works for the fields of a dataclass. The usual way stays `L=(5.8, 6.2)`.

### Claims

| You want | Write |
|---|---|
| one limit, or two | `lambda s: s <= 235e6`, `lambda s: abs(s) <= 235e6` |
| both of two claims | `lambda y: (y.a > 0) & (y.b < 1)`, or a list `[y.a > 0, y.b < 1]` |
| at least one of two claims | the same with a vertical bar in place of `&` |
| the greatest output | `lambda y: y.wins("normal")`, `y.wins("normal", by=0.5)` |
| a claim that names an input | `lambda y, vibration: y.alarm <= 10 * vibration` |

Put each comparison in parentheses. Python cannot pass `and`, `or`, `not`, `if` and `0 < y.a < 1` to Englib. They
raise an exception; they are never read in another way. For a design formula, the claim is one or more limits of the
result.

### What can go wrong

| Exception | What it means |
|---|---|
| `Disproved` | the claim is false; `.counterexample` has the inputs, and `.output` the result there |
| `NotProven` | no proof was found, and no counterexample. The claim may be true. (`Disproved` is a `NotProven` too) |
| `OutsideProof` | nothing is proved for this call: an input is outside its range, or is not a number |
| `StaleProof` | the stored proof is missing, damaged, or about another network, formula, claim or range |
| `CheckerMissing` | the checker is not installed or gave no clear answer; nothing was decided |

`englib.EnglibError` stands for all of them.

### On your machine, in tests, in service

Commit the folder `englib_proofs` with your program. The environment variable `ENGLIB_MODE`, or the argument `mode`,
says what the first call does:

- `auto` (the default): it uses the stored proof if it is about the same function, claim and ranges. Otherwise it
  searches a new one and stores it;
- `check`, for tests and continuous integration: it never searches. The checker verifies the stored certificate again;
- `stored`, for a program in service: it never searches and does not need the checker. **The stored file is then
  trusted**, so let your tests run with `check`.

`stress.prove()` proves the claim now, without a call. The page [stored proofs](stored-proofs.md) describes the files
and what a reader checks, for all languages.

### The command `englib`

Three commands look at all the functions with `englib.proved` in a file or a folder. They import each file, so keep
the main part of a script under `if __name__ == "__main__":`.

```bash
englib prove .       # prove what has no proof, or an old one, and store it
englib check .       # let the checker verify the stored proofs again; nothing is searched
englib status .      # which proofs are up to date? the checker does not run
```

```text
PROVED      pump.answer: normal > alarm, for flow from 0 to 1, vibration from 0 to 0.3, in binary64: stored proof, checked again
OUT OF DATE beam.stress: the stored proof … is about something else: the formula changed since it was made. Prove the claim again
1 proved, 1 out of date
```

| Exit status | Meaning |
|---|---|
| 0 | every claim is proved, and its proof is up to date |
| 1 | a proof is missing or out of date, or a claim is false or not proved |
| 2 | not decided: a file cannot be imported, a function cannot be read, there is no checker, or no claim was found |

Methods are skipped, because their proofs belong to objects. Use them in a test.

### In your tests, with pytest

`pytest --englib` makes a test of each function with `englib.proved`, in every Python file, beside your usual tests. To
have it always, write `englib = true` under `[tool.pytest.ini_options]` in `pyproject.toml`. The calls of Englib inside
your own tests need nothing special: they raise when a claim is not proved.

```text
beam.py ..                                                               [ 66%]
tests/test_beam.py .                                                     [100%]
==================================== englib ====================================
3 claims proved
assumed, to check by other means:
  - the formula is the right model
  - the input ranges cover the real values
```

### In GitHub Actions

Commit the folders `englib_proofs`, and let a job check them. It fails when somebody changed a formula or a network
and forgot the proof:

```yaml
jobs:
  proofs:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v7
      - uses: actions/setup-python@v7
        with:
          python-version: "3.12"
      - run: pip install "englib-cert[numpy,check]"
      - run: englib check .
```

If you run pytest there, this is enough in place of the last line:

```yaml
      - run: pytest --englib
        env:
          ENGLIB_MODE: check
```

### Common questions about a model

Each of these gives a `Proof`, or raises:

```python
englib.same_class(monitor, reading, 0.1)              # same answer when each input changes by 0.1?
englib.trend(monitor, "vibration", "rises", of=lambda y: y.alarm, flow=(0, 1), vibration=(0, 0.3))
englib.close_to(monitor, "binary16", by=0.02, flow=(0, 1), vibration=(0, 0.3))     # or a pruned network
englib.error_rate(wrong, below=0.01, confidence=0.95)         # wrong: True or False for each test item
englib.few_tests(tests, flow=(2, 10), slopes={"flow": 0.25}, uncertainty=0.2, max_error=1.2)
englib.vnnlib("network.onnx", "property.vnnlib")
englib.require(certificate)                           # any certificate, from any program
```

When `few_tests` cannot show the claim, the exception says where the next test helps most (`.next_test`). Its
`slopes` are what you assume about reality: Englib cannot check them. `trend`, `vnnlib` and `close_to` with another
network are about exact arithmetic, without rounding. The [machine-learning guide](machine-learning.md) explains all
of this.

### What was assumed

A proof takes some things for granted, for example that the formula is the right model. A success is silent, but it
leaves a line in the report of the program:

```python
print(englib.report())      # proved, not proved, skipped, assumed
```

Most examples so far are in [`examples/python/claims_beside_code.py`](../examples/python/claims_beside_code.py). The
rest of this page is about results that you computed with another tool. Its examples are in
[`examples/python/daily_usage.py`](../examples/python/daily_usage.py), with their real output.

## Is this steel beam strong enough, and stiff enough?

A simply supported IPE 300 carries a uniform load of 20 to 25 kN/m over a span of 5.8 to 6.2 m.
Write the formula as a normal Python function. Add the ranges and the limit on top:

```python
import englib

@englib.robust(w=(20e3, 25e3), L=(5.8, 6.2), high=235e6)
def stress(w, L):
    """Bending stress (Pa): w L² / 8 / W, with W = 557 cm³."""
    return w * L**2 / 8 / 557e-6

stress(22e3, 6.0)    # 177.7e6: still a plain function
stress.check()       # checks every load and span in the ranges, not just a few
```

```text
PROVED      stress at most 235 MPa: 151 to 216 MPa over all loads and spans
```

`robust` proves only when you call `.check()`, and does not guard the calls; `proved`, above, does both.

If the span can reach 6.6 m, the answer gives the worst case and a fix:

```text
NOT PROVED  at w = 25000, L = 6.6 it is 244000000 or more.
            A fix that passes the check: keep L at 6.471 or less (now up to 6.6).
```

The same works for the deflection, `5 w L⁴ / (384 E I)`, divided by the span. Here the beam is
strong enough but sags too much for a limit of span/250:

```text
PROVED      deflection at most span/200
NOT PROVED  deflection at most span/250: at w = 25000, L = 6.2 it is 0.00442 or more.
            A fix that passes the check: keep w at 22610 or less (now up to 25000).
```

The limits (235 MPa, span/200) are the ones you choose for your project. Englib does not pick
them for you.

## Does this column buckle?

A steel column, pinned at both ends, HEB 200 about its weak axis. Its load is 1.0 to 1.2 MN. We
want Euler's buckling load `π² E I / L²` to be at least 2.5 times the load:

```python
@englib.robust(P=(1.0e6, 1.2e6), L=(3.0, 3.5), low=2.5)
def buckling_margin(P, L):
    return 3.14159**2 * 210e9 * 2003e-8 / L**2 / P
```

```text
PROVED      at least 2.82 times the load, for heights 3.0 to 3.5 m
NOT PROVED  for heights up to 4.5 m: at P = 1200000, L = 4.5 it is 1.71 or less.
            A fix that passes the check: keep L at 3.714 or less (now up to 4.5).
```

For a whole structure, compute the stiffness matrix `K` and the geometric matrix `KG` as usual,
then `englib.buckling(K, KG, factor=2.5)` proves it stays stable for every load factor up to 2.5.

## How much head does this pipe lose, and does the pump cover it?

First the friction factor. You solve Colebrook's equation with `brentq`. Englib checks that the
answer really solves it, and that there is no other solution nearby:

```python
lam = brentq(colebrook, 0.005, 0.1, args=(eps, D, Re))
englib.root(colebrook, lam, unique=True, eps=0.045e-3, D=0.2, Re=2e5)
```

```text
PROVED      the only root lies in [0.017259086, 0.017259121]
NOT PROVED  the Swamee-Jain value 0.017303 is not a solution (to 1e-6)
```

Then the head lost along 500 m of 200 mm pipe (Darcy–Weisbach), for every friction factor and
every speed in the range. The pump gives 7 m:

```python
@englib.robust(lam=(0.016, 0.019), v=(1.0, 1.6), high=7.0)
def head_loss(lam, v):
    return lam * 500 / 0.2 * v**2 / (2 * 9.81)
```

```text
PROVED      head loss 2.0 to 6.2 m: the pump is enough
NOT PROVED  with speeds up to 2 m/s: 9.68 m or more at lam = 0.019, v = 2.
            A fix that passes the check: keep v at 1.699 or less (now up to 2).
```

For a whole water network (reservoirs, loops, demands), use the
[`pipe-network` certificate](kinds/pipe-network.md): Englib checks that the flows balance at
every node and that the head losses match the pipes.

## Does this building sway or vibrate too much?

A three-storey frame under wind. You solve `K u = f` with numpy. Englib checks the answer, and
that every floor moves at most H/500 = 18 mm:

```python
u = np.linalg.solve(K, f)
englib.solve(K, f, u, limit=9.0 / 500)
```

```text
PROVED      every floor within 18 mm
NOT PROVED  with H/600 = 15 mm: the top floor moves 17.5 mm
```

Its natural frequencies must stay clear of a fan running at 4.5 to 5.5 Hz:

```python
englib.frequencies(K, M, above=2.0, avoid=[(4.5, 5.5)])
```

```text
PROVED      frequencies 2.85, 7.81 and 10.80 Hz: all above 2 Hz, none in the fan's band
NOT PROVED  a band of 7.5 to 8.0 Hz: the second frequency (7.81 Hz) may lie in it
```

## Does this tank overflow?

A tank of 2 m², filled at 50 L/s, empties through an outlet. You simulate it with `solve_ivp`.
Englib checks that the true level, not only the computed one, stays below the overflow at 1.5 m:

```python
sol = solve_ivp(tank, (0, 600), [0.2], args=(0.05,), max_step=10)
englib.ivp(tank, sol, q=0.05, high=[1.5], names=["h"])
```

```text
PROVED      inflow 50 L/s: the level stays below 1.5 m for 10 minutes
NOT PROVED  inflow 60 L/s: h may go up to 1.503 m after about 165 s
```

## Which plants should run?

Three power plants, at 20, 35 and 50 €/MWh, must cover 500 MW. You get a plan from `linprog`.
Englib checks that it meets every limit and that no plan is cheaper:

```text
PROVED      scipy's plan is the cheapest: 15 250 €/h
NOT PROVED  a hand-made plan (200, 0, 300 MW) costs 3 750 €/h more than the best
```

## Can a machine switch between two controllers at any time?

Each controller alone is stable, but switching between them can still make the state grow. A
proof is one matrix `P` with `A_mᵀ P A_m ≼ ρ P` in both modes and `ρ < 1`: a linear matrix
inequality (LMI). A solver gives `P` and `ρ` in floating point. At its optimum the LMI is
singular, so claiming the solver's own `ρ` exactly fails by a hair. Let Englib round `P` and
choose `ρ` exactly instead, or let it find `P` itself:

```python
englib.lyapunov([A1, A2], P, rho=rho)   # the solver's exact claim: refused
englib.lyapunov([A1, A2], P)            # P rounded, rate chosen exactly: proved
englib.lyapunov([A1, A2])               # no solver: Englib searches for P
```

```text
NOT PROVED  the solver's P with its own rate 0.7915843
            modes[0].D2[1] is negative: rho·P - Aᵀ·P·A is not positive semidefinite in mode 0,
            so V may not shrink by rho ≈ 0.791584 there (rho too small for this P)
PROVED      the solver's P, rounded, with the rate chosen exactly
            exponentially stable for every switching sequence: rho ≈ 0.791585
PROVED      no solver, Englib finds P
            exponentially stable for every switching sequence: rho ≈ 0.791602
```

## What a check gives back

Each check returns a `Proof`:
- `ok`: proved or not;
- `summary`: what was proved;
- `error`: why not, often with a fix;
- `evidence`: what you must still check yourself, for example that `K` and `M` describe the
  real structure;
- `value`.

In a notebook it shows as a short report. `proof.save("frame.json")` keeps the certificate next
to your calculation, so anyone can check it again with `scripts/englib-check`.

**When a check fails**, it raises `englib.NotProven` (or `englib.Disproved`, with the inputs that break a formula's
limit) by default, so a script stops at the first
problem. Pass `strict=False` to get the `Proof` back instead.

**Many checks at once** run the checker only once:

```python
with englib.checks() as block:
    englib.solve(K, f, u, limit=0.018)
    stress.check()                  # with proved: answer.prove()
print(block)        # one line per check; raises at the end if one failed
```

**Formulas** for `robust` and `within` are those of the first section: `+ - * / **`, `min`, `max`,
`abs` and numpy functions, and `if` only where its answer is the same on the whole ranges.

**Numbers.** A float counts as the decimal it prints as: `0.1` is exactly 1/10. A `Fraction` or
an `int` is exact. So the check is about the numbers you see.

## The checks, by the tool you already use

| You computed | One line to check it | What is proved |
|---|---|---|
| a design formula | `@englib.robust(...)` or `englib.within(f, w=(20e3, 25e3), high=235e6)` | the limit holds for **every** input in the ranges |
| `np.linalg.solve(K, f)` | `englib.solve(K, f, u, limit=m)` | `u` is close to the exact solution (to 0.1 %); every `\|u_i\| ≤ m` |
| `scipy.linalg.eigh(K, M)` | `englib.frequencies(K, M, above=2, avoid=[(4.5, 5.5)])` | where the first frequencies are (Hz); all above 2 Hz; none in the band |
| a buckling analysis | `englib.buckling(K, KG, factor=2.5)` | stable for every load factor up to 2.5; where the buckling factors are |
| `scipy.optimize.brentq` | `englib.root(g, x, unique=True, **other_inputs)` | the equation has a solution within 1e-6 of `x`, and only one there |
| `scipy.optimize.linprog` | `englib.linprog(c, A_ub, b_ub, A_eq, b_eq)` | the plan meets every limit and no plan is cheaper |
| `scipy.integrate.solve_ivp` | `englib.ivp(rhs, sol, high=[1.5], q=0.05)` | the true solution stays near the computed path, and below 1.5 |
| a neural network | `@englib.proved(...)`, `englib.same_class(...)`, … | the claim holds for **every** input in the ranges |
| an LMI solver (cvxpy, MATLAB, scipy) | `englib.lyapunov([A1, A2], P)` | `V(x) = xᵀPx` shrinks by `ρ < 1` at every step, whatever the mode |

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

A check that fails stops with the error `englib:NotProven`, or `englib:Disproved` if there are inputs
that break the limit of a formula; add `'strict', false` to get the answer as a struct (`ok`, `what`,
`summary`, `error`, `evidence`, `value`). Formulas are anonymous functions, `@(w, L) w*L^2/8/W`, or
text: `+ - * / ^` (also `.* ./ .^`), `pi`, `sqrt`, `exp`, `log`, `log10`, `sin`, `cos`, `tan`, `atan`,
`asin`, `acos`, `abs`, `min(a, b)`, `max(a, b)`. `help englib.solve` says more, and so for each function.

These functions call `python3 -m englib`, so Python with numpy and scipy must be installed (set
`ENGLIB_PYTHON` to use another Python). `englib.require`, for any certificate, and
`englib.loadProof`, for a [stored proof](stored-proofs.md), need only the checker. All are written for
Octave 7 or later and MATLAB R2016b or later. CI runs their tests in Octave 8; MATLAB itself is not
tested yet.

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

## Bigger problems

Whole trusses, pipe networks, power grids, reactors and many more have their own certificate
kinds: your program writes a JSON file, and `scripts/englib-check` checks it. See the
[list of certificate kinds](certificate-kinds.md), the [certificate format](certificate-format.md)
and the producers in `python/englib_cert`.

## Worked examples

[Examples by problem](examples-by-problem.md) lists about 240 examples by topic, each with the
question it answers.

* [`examples/python/daily_usage.py`](../examples/python/daily_usage.py): every problem of this
  page after its first section, each with a case that is proved and a case that is refused.
* [`examples/python/Englib_daily_usage.ipynb`](../examples/python/Englib_daily_usage.ipynb) (a
  notebook) and [`examples/matlab/daily_usage.m`](../examples/matlab/daily_usage.m) (MATLAB or
  Octave): the frame, the beam's stress, the friction factor, the dispatch and the tank.

## What a proof means

A proof covers the stated model and numbers. It does not say that the model fits the real
structure, or that the structure is safe. Each proof lists what it still needs (`evidence`):
for example, that `K` and `M` are the right model, or that the input ranges cover the real
values.
