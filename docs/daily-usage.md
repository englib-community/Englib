# Daily usage

You do your calculation as usual, in Python, MATLAB or Octave. Then one more line asks Englib to check it. Englib
calculates the claim again with exact fractions, by rules that are proved in Lean. You need no Lean.

This page shows the usual problems first, each in a few lines with its real answer. The details come after them. The
data are invented but typical.

**Start**: [Install](#install) · [A claim beside your function](#a-claim-beside-your-function) ·
[The three answers](#the-three-answers) · [With release 0.9.4](#with-release-094)

**Usual problems**: [Is this steel beam strong enough, and stiff enough?](#is-this-steel-beam-strong-enough-and-stiff-enough) ·
[Does this column buckle?](#does-this-column-buckle) ·
[How much head does this pipe lose?](#how-much-head-does-this-pipe-lose-and-does-the-pump-cover-it) ·
[Does this building sway or vibrate too much?](#does-this-building-sway-or-vibrate-too-much) ·
[Does this tank overflow?](#does-this-tank-overflow) · [Which plants should run?](#which-plants-should-run) ·
[Can a machine switch between two controllers?](#can-a-machine-switch-between-two-controllers-at-any-time) ·
[Does a neural network give a false alarm?](#does-a-neural-network-give-a-false-alarm) ·
[What do a few tests show?](#what-do-a-few-tests-show)

**Which line do I need?** [The checks, by the tool you already use](#the-checks-by-the-tool-you-already-use)

**Details**: [Formulas](#what-a-formula-may-contain) · [Inputs](#inputs) · [Claims](#claims) ·
[Exceptions](#what-can-go-wrong) · [What a check gives back](#what-a-check-gives-back) ·
[What was assumed](#what-was-assumed)

**In a project**: [Stored proofs](#on-your-machine-in-tests-in-service) · [The command `englib`](#the-command-englib) ·
[pytest](#in-your-tests-with-pytest) · [GitHub Actions](#in-github-actions)

**Other tools**: [MATLAB and Octave](#matlab-and-octave) · [Mathematica](#mathematica) ·
[Any other program](#any-other-program) · [Bigger problems](#bigger-problems)

## Install

```bash
pip install "englib-cert[numpy,check]"
```

You need Python 3.10 or later. This installs two Python packages, `englib` and `englib_cert`, with numpy, scipy and the
checker, a program of a few megabytes. Nothing leaves your computer.

**Which version?** Release 0.9.4 has `englib.solve`, `frequencies`, `buckling`, `root`, `linprog`, `ivp`, `lyapunov`,
`within`, `robust` and `checks`. The rest of this page comes with release 0.9.5: `englib.proved`, `prove`, `few_tests`,
`require` and `report`, the checks of neural networks, stored proofs, and the command `englib`. Until then, take the
[development version](tutorial.md#1-install).

## A claim beside your function

Say what must be true, above the function that calculates it:

```python
import englib

@englib.proved(w=(20e3, 25e3), L=(5.8, 6.2),
               ensures=lambda s: s <= 235e6)
def stress(w, L):
    """Bending stress in Pa: w L² / 8 / W."""
    return w * L**2 / 8 / 557e-6

print(round(stress(22e3, 6.0) / 1e6, 1), "MPa")
```

```text
177.7 MPa
```

`w` and `L` have a range each. After `ensures` stands the **claim** about the result `s`. You choose the limit.

The **first call** proves the claim for every load and every span in the ranges, and stores the proof in the folder
`englib_proofs`. If it is proved, nothing else happens. Each later call only compares its inputs with the ranges:

![Prove once, then guard each call](figures/guard.svg)

```python
try:
    stress(22e3, 6.5)
except englib.OutsideProof as e:
    print(e)
```

```text
L = 6.5 is outside the proved range, 5.8 to 6.2: nothing is proved for this call
```

**Ask once, without a decorator.** `englib.prove` answers one question now. It stores nothing and guards no calls:

```python
print(englib.prove(stress, lambda s: s >= 0, w=(20e3, 25e3), L=(5.8, 6.2)))
```

```text
PROVED  guide.stress: result >= 0, for w from 20000 to 25000, L from 5.8 to 6.2: formula in [150987432.6750, 215664272.8905] on the whole box
```

## The three answers

| Answer | Meaning | What your program sees |
|---|---|---|
| `PROVED` | the claim is true for every input in the ranges | nothing: it goes on |
| `FALSE` | the claim is false, and you get the inputs that break it | the exception `englib.Disproved` |
| `NOT PROVED` | no proof was found. The claim may be true or false | the exception `englib.NotProven` |

An exception stops a script at the first problem, so you cannot miss it. On this page we want to see the answer and go
on, so we write `strict=False`:

```python
answer = englib.prove(stress, lambda s: s <= 235e6, w=(20e3, 25e3), L=(5.8, 6.6), strict=False)
print(answer)
```

```text
FALSE  guide.stress: result <= 235000000, for w from 20000 to 25000, L from 5.8 to 6.6: at w = 25000, L = 6.6 the result is 244390000. A fix that passes the check: keep L at 6.471 or less (now up to 6.6).
```

Read it from the end: a span of at most 6.471 m would pass. (`guide.stress` is the function, with the name of its file.)

## With release 0.9.4

Release 0.9.4 has `englib.robust` and `englib.within`. They check the same kind of claim, with a lowest or a highest value
in place of `ensures`. `robust` proves only when you call `.check()`, and it does not guard the calls:

```python
@englib.robust(w=(20e3, 25e3), L=(5.8, 6.2), high=235e6)
def stress_too(w, L):
    return w * L**2 / 8 / 557e-6

print(stress_too.check())
```

```text
PROVED  stress_too ≤ 2.35e+08 for all inputs in range: formula in [150987432.6750, 215664272.8905] on the whole box
```

Both stay in the next releases. In new programs, prefer `proved`.

---

## Is this steel beam strong enough, and stiff enough?

The stress was checked above. Now the deflection, `5 w L⁴ / (384 E I)`, divided by the span. Two limits are common: the
span divided by 200, and by 250.

```python
def sag(w, L):
    """Deflection divided by the span: IPE 300, steel."""
    return 5 * w * L**3 / (384 * 210e9 * 8356e-8)

for part in (200, 250):
    print(englib.prove(sag, lambda r: r <= 1 / part, w=(20e3, 25e3), L=(5.8, 6.2), strict=False))
```

```text
PROVED  guide.sag: result <= 0.005, for w from 20000 to 25000, L from 5.8 to 6.2: formula in [0.0028, 0.0045] on the whole box
FALSE  guide.sag: result <= 0.004, for w from 20000 to 25000, L from 5.8 to 6.2: at w = 25000, L = 6.2 the result is 0.00442116. A fix that passes the check: keep w at 22610 or less (now up to 25000).
```

The beam is strong enough, but for the second limit it sags too much. This is where, and the dashed line is the proposed
change:

![The claim on the deflection is false in one corner of the ranges](civil-guide/too-much-sag.svg)

## Does this column buckle?

A steel column, HEB 200, with a hinge at both ends. Its load is 1.0 to 1.2 MN. We want Euler's buckling load
`π² E I / L²` to be at least 2.5 times the load:

```python
def buckling_margin(P, L):
    """Buckling load divided by the load, about the weak axis."""
    return 3.14159**2 * 210e9 * 2003e-8 / L**2 / P

for tallest in (3.5, 4.5):
    print(englib.prove(buckling_margin, lambda n: n >= 2.5,
                       P=(1.0e6, 1.2e6), L=(3.0, tallest), strict=False))
```

```text
PROVED  guide.buckling_margin: result >= 2.5, for P from 1000000 to 1200000, L from 3 to 3.5: formula in [2.8241, 4.6128] on the whole box
FALSE  guide.buckling_margin: result >= 2.5, for P from 1000000 to 1200000, L from 3 to 4.5: at P = 1200000, L = 4.5 the result is 1.70841. A fix that passes the check: keep L at 3.714 or less (now up to 4.5).
```

![A column buckles when its load reaches the Euler load](civil-guide/buckling.svg)

For a whole structure, your program gives the stiffness matrix `K` and the geometric matrix `KG`. Then
`englib.buckling(K, KG, factor=2.5)` proves that it stays stable for every load factor up to 2.5.

## How much head does this pipe lose, and does the pump cover it?

First the friction factor. Colebrook's equation has no formula for its answer, so you solve it with `brentq`. Englib
proves that the answer really solves it, and that there is no other solution nearby:

```python
import numpy as np
from scipy.optimize import brentq

def colebrook(lam, eps, D, Re):
    return 1 / np.sqrt(lam) + 2 * np.log10(eps / (3.7 * D) + 2.51 / (Re * np.sqrt(lam)))

pipe = dict(eps=0.045e-3, D=0.2, Re=2e5)
lam = brentq(colebrook, 0.005, 0.1, args=tuple(pipe.values()))
print(englib.root(colebrook, lam, unique=True, **pipe))
```

```text
PROVED  one and only one solution of colebrook = 0 in [0.0172590863, 0.0172591208]: the only root lies in [0.017259086, 0.017259121]
```

Then the head lost along 500 m of this pipe, for every friction factor and every speed in the ranges. The pump gives
7 m:

```python
def head_loss(lam, v):
    """Head loss (m), Darcy-Weisbach: 500 m of a 200 mm pipe."""
    return lam * 500 / 0.2 * v**2 / (2 * 9.81)

for fastest in (1.6, 2.0):
    print(englib.prove(head_loss, lambda h: h <= 7,
                       lam=(0.016, 0.019), v=(1.0, fastest), strict=False))
```

```text
PROVED  guide.head_loss: result <= 7, for lam from 0.016 to 0.019, v from 1 to 1.6: formula in [2.0387, 6.1978] on the whole box
FALSE  guide.head_loss: result <= 7, for lam from 0.016 to 0.019, v from 1 to 2: at lam = 0.019, v = 2 the result is 9.684. A fix that passes the check: keep v at 1.699 or less (now up to 2).
```

![The head lost in the pipe, and the head that the pump gives](figures/pump-head.svg)

For a whole water network, with loops and demands, use the certificate [`pipe-network`](kinds/pipe-network.md).

## Does this building sway or vibrate too much?

A frame of three storeys in the wind. You solve `K u = f` with numpy. Englib proves how far the answer can be from the
exact one, and that every floor moves by at most 18 mm (the height divided by 500):

```python
k = 40e6
K = np.array([[2*k, -k, 0], [-k, 2*k, -k], [0, -k, k]])     # stiffness, N/m
wind = np.array([50e3, 100e3, 150e3])                       # N
u = np.linalg.solve(K, wind)

print(englib.solve(K, wind, u, limit=0.018))
print(englib.solve(K, wind, u, limit=0.015, strict=False))
```

```text
PROVED  K u = f (3 unknowns) within limits: 3 unknowns, error at most 0.000000001
NOT PROVED  K u = f (3 unknowns) within limits: entry 3: |v| plus the error bound is 0.017501; the limit is 0.015000
```

![A frame of three storeys in the wind: how far each floor moves](figures/storeys.svg)

A fan on the roof turns 4.5 to 5.5 times per second. No natural frequency of the building may lie in this band:

```python
M = np.diag([30e3, 30e3, 20e3])                             # mass of each floor, kg
print(englib.frequencies(K, M, above=2.0, avoid=[(4.5, 5.5)]))
print(englib.frequencies(K, M, avoid=[(7.5, 8.0)], strict=False))
```

```text
PROVED  first 3 frequencies located; all above 2 Hz and none in [4.5, 5.5] Hz: frequency 1 in [2.850554, 2.850561) Hz; frequency 2 in [7.807025, 7.807042) Hz; frequency 3 in [10.801843, 10.801866) Hz; counted from the lowest, with repeats; every natural frequency is above 2.000000 Hz; none lies in [4.500000, 5.500000] Hz
NOT PROVED  first 3 frequencies located; none in [7.5, 8] Hz: some natural frequency may lie in the band [7.500000, 8.000000] Hz
```

The frequencies are *counted* from the lowest, so you know that none is missing.

## Does this tank overflow?

A tank of 2 m² is filled, and empties through an outlet. You simulate the level with `solve_ivp`. Englib proves that the
**true** level, not only the simulated one, stays below the overflow at 1.5 m:

```python
from scipy.integrate import solve_ivp

def tank(t, y, q):
    """The level changes by (inflow - outflow) / area."""
    return [(q - 0.01 * np.sqrt(2 * 9.81 * y[0])) / 2.0]

for q in (0.05, 0.06):                                      # inflow, m³/s
    sol = solve_ivp(tank, (0, 600), [0.2], args=(q,), max_step=10, rtol=1e-10, atol=1e-12)
    print(englib.ivp(tank, sol, q=q, high=[1.5], names=["h"], strict=False))
```

```text
PROVED  path of 1 state(s) over t ∈ [0, 600] within limits: every true solution stays within 0.000002658 of the path in every value (errors measured in the new coordinates), from 0.000000 to 600.000000, and within the limits
NOT PROVED  path of 1 state(s) over t ∈ [0, 600] within limits: h may go up to 1.503477 on step 49 (from 163.256121 to 168.803628), above the limit 1.500000
```

![The level in the tank over ten minutes, for two inflows](figures/tank.svg)

## Which plants should run?

Three power plants, at 20, 35 and 50 € per MWh, must give 500 MW together. `linprog` finds a plan. Englib proves that it
meets every limit, and that no plan is cheaper:

```python
price = [20, 35, 50]
plants = dict(A_ub=np.eye(3), b_ub=[200, 250, 300], A_eq=[[1, 1, 1]], b_eq=[500])
print(englib.linprog(price, **plants))
print(englib.linprog(price, **plants, result=[200, 0, 300], strict=False))
```

```text
PROVED  plan cost 15250 is the lowest (within 0): cost 15250.0000
NOT PROVED  plan cost 19000 is the lowest (within 0): the gap is 3750.000000; at most 0.000000 was claimed
```

![Two plans for 500 MW, and their cost](figures/dispatch.svg)

## Can a machine switch between two controllers at any time?

Each controller alone is stable. But if a machine switches between them, its state can still grow. The proof is one
matrix `P`: it defines ellipses that shrink by a factor `ρ < 1` at each step, with either controller. This is a *linear
matrix inequality* (LMI). Englib searches for `P`, or takes the one of your solver:

```python
A1 = np.array([[0.6, 0.5], [-0.3, 0.7]])
A2 = np.array([[0.7, -0.2], [0.6, 0.5]])
print(round(englib.lyapunov([A1, A2]).value, 4))            # the factor ρ
```

```text
0.7916
```

![The state stays inside ellipses that shrink at every step, whatever the switching](figures/switching.svg)

**You have `P` from cvxpy, MATLAB or scipy?** Write `englib.lyapunov([A1, A2], P)`. Englib rounds `P` and chooses `ρ`
exactly. If you also give the solver's own `ρ`, the claim often fails by a hair: at its best point the inequality has
no room left for rounding.

## Does a neural network give a false alarm?

`englib.network` takes the layers (weights and biases, with a ReLU between them), the path of an ONNX file, or a PyTorch
`Sequential`. This small one watches a pump, and says "normal" or "alarm":

```python
layers = [([[2.0, -1.0], [-1.0, 3.0]], [0.5, -0.25]),
          ([[-1.0, 0.5], [1.0, 2.0]], [3.5, -2.0])]
monitor = englib.network(layers, inputs=["flow", "vibration"], outputs=["normal", "alarm"])

@englib.proved(flow=(0, 1), vibration=(0, 0.3), ensures=lambda y: y.normal > y.alarm)
def answer(flow, vibration):
    return monitor(flow, vibration)

print(answer(0.5, 0.2).largest)
```

```text
normal
```

In these ranges it never says "alarm". The claim is about the network **as it runs**, with the rounding of its number
format. If you train it again, the old proof is not used: the call raises `StaleProof` until you prove the claim again.
The function must give the network its inputs, and return its output, as they are.

More questions, each in one line:

```python
box = dict(flow=(0, 1), vibration=(0, 0.3))
wrong = [True] * 3 + [False] * 997                          # 3 wrong answers in 1000 tests
for proof in (
    englib.same_class(monitor, [0.5, 0.2], 0.1),            # each input changes by 0.1
    englib.close_to(monitor, "binary16", by=0.02, **box),   # the same network in half precision
    englib.error_rate(wrong, below=0.01),
    englib.trend(monitor, "vibration", "rises", of=lambda y: y.alarm, **box, strict=False),
):
    print("PROVED" if proof.ok else "FALSE ", proof.what)
```

```text
PROVED the answer stays 'normal' within 0.1 of the point, in binary64
PROVED the network run in binary16 stays within 0.02, 0.02 of the network, for flow from 0 to 1, vibration from 0 to 0.3
PROVED the error rate is at most 1 %, at confidence 95 % (3 errors in 1000 items)
FALSE  alarm never falls when vibration rises, for flow from 0 to 1, vibration from 0 to 0.3
```

The last answer is a surprise, and a useful one: near a vibration of 0, this network lowers its alarm when the vibration
*rises*. The full message gives the two points.

`englib.vnnlib("network.onnx", "property.vnnlib")` proves a property in the [VNN-LIB format](vnnlib.md). `trend`, `vnnlib`,
and `close_to` with another network, are about exact arithmetic, without rounding. The
[machine-learning guide](machine-learning.md) explains all of this.

## What do a few tests show?

You have a model and a few real tests. If you know how fast the error of the model can change, each test also speaks for
the points around it:

```python
known = dict(slopes={"flow": 0.25}, uncertainty=0.2, max_error=1.2)
tests = [dict(flow=4, measured=2.55, predicted=2.93)]
try:
    englib.few_tests(tests, flow=(2, 10), **known)
except englib.NotProven as e:
    print("make the next test at", e.next_test)
```

```text
make the next test at {'flow': 10.0}
```

The `slopes` are what you assume about reality: Englib cannot check them. The
[guide for civil engineers](civil-engineering.md#17-a-model-and-a-few-real-tests) shows a complete case, and
[`few-tests-validation`](kinds/few-tests-validation.md) the conditions.

---

## The checks, by the tool you already use

| You calculated | One line to check it | What is proved |
|---|---|---|
| a design formula | `@englib.proved(...)`, or `englib.prove(f, claim, w=(20e3, 25e3))` | the claim holds for **every** input in the ranges |
| `np.linalg.solve(K, f)` | `englib.solve(K, f, u, limit=m)` | `u` is close to the exact solution (to 0.1 %), and every entry of `u` is within `m` |
| `scipy.linalg.eigh(K, M)` | `englib.frequencies(K, M, above=2, avoid=[(4.5, 5.5)])` | where the frequencies are (Hz); all are above 2 Hz; none is in the band |
| a buckling analysis | `englib.buckling(K, KG, factor=2.5)` | stable for every load factor up to 2.5; where the buckling factors are |
| `scipy.optimize.brentq` | `englib.root(g, x, unique=True, **other_inputs)` | the equation has a solution within 1e-6 of `x`, and only one there |
| `scipy.optimize.linprog` | `englib.linprog(c, A_ub, b_ub, A_eq, b_eq)` | the plan meets every limit, and no plan is cheaper |
| `scipy.integrate.solve_ivp` | `englib.ivp(rhs, sol, high=[1.5], q=0.05)` | the true solution stays near the simulated one, and below 1.5 |
| a matrix from cvxpy, MATLAB or scipy | `englib.lyapunov([A1, A2], P)` | `xᵀPx` shrinks by `ρ < 1` at every step, with every controller |
| a neural network | `@englib.proved(...)`, `englib.same_class(...)`, … | the claim holds for **every** input in the ranges |
| a model and a few tests | `englib.few_tests(tests, slopes=..., load=(100, 600))` | the error of the model is within a limit in the whole range |
| a certificate, from any program | `englib.require(certificate)` | the claim of its [kind](certificate-kinds.md) |

---

## What a formula may contain

`+ - * / **`, numbers, `min`, `max`, `abs`, and numpy functions: `np.sqrt`, `np.exp`, `np.log`, `np.sin`, `np.clip`,
`np.hypot`, … Use these in place of those of `math`, which take only one number at a time. (`min`, `max` and `abs` need the
checker of release 0.9.5.)

So a limited command is written as usual:

```python
def command(error, speed):
    return np.clip(3 * error - 0.5 * speed, -2, 2)

print(englib.prove(command, lambda u: abs(u) <= 2, error=(-5, 5), speed=(-10, 10)).ok)
```

```text
True
```

The formula needs a value everywhere in the ranges. If a divisor can be 0, or a square root can be taken of a negative
number, you get an error that says where.

**`if`.** Englib reads the function once, for whole ranges. So a comparison in it must have *the same answer for every
input in the ranges*. With spans from 5.8 to 6.2 m, `if L > 5:` is fine, and `if L > 6:` is not. Then you get an error that
names the line:

```text
TypeError: beam.stress: Englib cannot read this function (beam.py, line 7: `if L > 6:`): L > 6 does not have one
answer for all inputs in the ranges, or Englib cannot see it. State one claim for each side, with ranges on which
the answer stays the same
```

`min` and `max` do not need this: they work for all ranges. Only in a function that your function calls, write
`np.minimum(a, b)` and `np.maximum(a, b)`.

**Numbers.** A float counts as the decimal that it prints as: `0.1` is exactly 1/10. A `Fraction` or an `int` is exact. So
the check is about the numbers that you see. The rounding of your own program is not covered for a formula.

**No proof found?** Make the ranges smaller, or cut them into parts. If you can, write the formula so that each input
appears only once.

## Inputs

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

If you like type annotations, a range can stand there instead: `L: Annotated[float, englib.Range(5.8, 6.2)]`. This also
works for the fields of a dataclass. The usual way stays `L=(5.8, 6.2)`.

## Claims

| You want | Write |
|---|---|
| one limit, or two | `lambda s: s <= 235e6`, `lambda s: abs(s) <= 235e6` |
| both of two claims | `lambda y: (y.a > 0) & (y.b < 1)`, or a list `[y.a > 0, y.b < 1]` |
| at least one of two claims | the same with a vertical bar in place of `&` |
| the greatest output | `lambda y: y.wins("normal")`, `y.wins("normal", by=0.5)` |
| a claim that names an input | `lambda y, vibration: y.alarm <= 10 * vibration` |

Put each comparison in parentheses. Python cannot pass `and`, `or`, `not`, `if` and `0 < y.a < 1` to Englib. They raise an
exception; they are never read in another way. For a design formula, the claim is one or more limits of the result.

## What can go wrong

| Exception | What it means |
|---|---|
| `Disproved` | the claim is false; `.counterexample` has the inputs, and `.output` the result there |
| `NotProven` | no proof was found, and no counterexample. The claim may be true. (`Disproved` is a `NotProven` too) |
| `OutsideProof` | nothing is proved for this call: an input is outside its range, or is not a number |
| `StaleProof` | the stored proof is missing, damaged, or about another network, formula, claim or range |
| `CheckerMissing` | the checker is not installed or gave no clear answer; nothing was decided |

`englib.EnglibError` stands for all of them.

## What a check gives back

Each check returns a `Proof`:

- `ok`: proved or not;
- `summary`: what was proved;
- `error`: why not, often with a fix;
- `evidence`: what you must still check yourself, for example that `K` and `M` describe the real structure;
- `value`: a number, where the check has one.

In a notebook it shows as a short report. `proof.save("frame.json")` keeps the certificate beside your calculation, so
that anyone can check it again with `englib-check frame.json`.

**Many checks at once** run the checker only once. The block raises at its end if one of them failed:

```python
with englib.checks() as block:
    englib.solve(K, wind, u, limit=0.018)
    englib.frequencies(K, M, above=2.0)
print(len(list(block)), "checks")
```

```text
2 checks
```

## What was assumed

A proof takes some things for granted, for example that the formula is the right model. A success is silent, but it leaves
a line in the report of the program. Print it at the end, and read the last part with a colleague:

```python
report = englib.report()
print(len(report.proved), "proved,", len(report.failed), "not proved")
for line in report.assumed[:3]:
    print("-", line)
```

```text
18 proved, 10 not proved
- the calculation in exact arithmetic: the rounding of the program that computes the formula is not covered
- the formula is the right model
- the input ranges cover the real values
```

---

## On your machine, in tests, in service

Commit the folder `englib_proofs` with your program. The environment variable `ENGLIB_MODE`, or the argument `mode`, says
what the first call does:

| Mode | For | The first call |
|---|---|---|
| `auto`, the default | your machine | uses the stored proof if it is about the same function, claim and ranges; otherwise it searches a new one and stores it |
| `check` | tests | never searches; the checker verifies the stored certificate again |
| `stored` | a program in service | never searches, and needs no checker |

In the mode `stored`, **the stored file is trusted**. So let your tests run with `check`.

`stress.prove()` proves the claim now, without a call. The page [stored proofs](stored-proofs.md) describes the files and
what a reader checks, for all languages.

## The command `englib`

Three commands look at all the functions with `englib.proved` in a file or a folder. They import each file, so keep the
main part of a script under `if __name__ == "__main__":`.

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

## In your tests, with pytest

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

## In GitHub Actions

Commit the folders `englib_proofs`, and let a job check them. It fails when somebody changed a formula or a network and
forgot the proof:

```yaml
jobs:
  proofs:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v7
      - uses: actions/setup-python@v7
        with:
          python-version: "3.12"
      - run: pip install "englib-cert[numpy,check]"      # from release 0.9.5
      - run: englib check .
```

If you run pytest there, this is enough in place of the last line:

```yaml
      - run: pytest --englib
        env:
          ENGLIB_MODE: check
```

---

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

A check that fails stops with the error `englib:NotProven`, or `englib:Disproved` if there are inputs that break the limit
of a formula. Add `'strict', false` to get the answer as a struct (`ok`, `what`, `summary`, `error`, `evidence`, `value`).

Formulas are anonymous functions, `@(w, L) w*L^2/8/W`, or text: `+ - * / ^` (also `.* ./ .^`), `pi`, `sqrt`, `exp`, `log`,
`log10`, `sin`, `cos`, `tan`, `atan`, `asin`, `acos`, `abs`, `min(a, b)`, `max(a, b)`. `help englib.solve` says more, and so
for each function.

These functions call `python3 -m englib`, so Python with numpy and scipy must be installed (set `ENGLIB_PYTHON` to use
another Python). `englib.require`, for any certificate, and `englib.loadProof`, for a [stored proof](stored-proofs.md),
need only the checker; [other languages](other-languages.md#matlab-and-octave) shows them. All are written for Octave 7 or
later and MATLAB R2016b or later. CI runs their tests in Octave 8. The tests
also passed in MATLAB R2021a, R2023b and R2026b.

## Mathematica

```mathematica
Get["/path/to/Englib/mathematica/Englib.wl"]
EnglibSolve[K, f, LinearSolve[N[K], N[f]], "Limit" -> 18/1000]
EnglibWithin[w L^2/8/(557*10^-6), {{w, 20000, 25000}, {L, 58/10, 62/10}}, "High" -> 235*10^6]
EnglibRoot[1/Sqrt[x] - 2, {x, 1/4}, "Unique" -> True]
```

Exact numbers stay exact. The answer is a `Success` or a `Failure` object. This package is **not tested**: Englib's CI has
no Mathematica. Reports and fixes are welcome.

## Any other program

Send a JSON request to `python3 -m englib`. It answers in JSON, with exit status 0 (proved), 1 (not proved) or 2 (a wrong
request):

```bash
echo '{"check": "within", "args": {"formula": "w*L^2/8/557e-6",
       "ranges": {"w": ["20e3", "25e3"], "L": ["5.8", "6.2"]}, "high": "235e6"}}' \
  | python3 -m englib
```

A program in C++, Rust, Java, TypeScript or Fortran can also guard its functions with a stored proof, without Python: see
[other languages](other-languages.md).

## Bigger problems

Whole trusses, pipe networks, power grids, reactors and many more have their own kinds of certificate. Your program
writes a JSON file, and `englib-check` checks it. See the [list of certificate kinds](certificate-kinds.md), the
[certificate format](certificate-format.md), and the functions in `python/englib_cert` that write certificates.

## Worked examples

[Examples by problem](examples-by-problem.md) lists about 400 questions by topic, each with its program.

* [`claims_beside_code.py`](../examples/python/claims_beside_code.py): claims beside a formula and a network;
* [`daily_usage.py`](../examples/python/daily_usage.py): the other problems of this page, each with a case that is proved
  and a case that is refused;
* [`Englib_daily_usage.ipynb`](../examples/python/Englib_daily_usage.ipynb), a notebook, and
  [`daily_usage.m`](../examples/matlab/daily_usage.m), for MATLAB or Octave: the frame, the beam, the friction factor, the
  power plants and the tank.

## What a proof means

A proof covers the stated model and numbers. It does not say that the model fits the real structure, or that the
structure is safe. Each proof lists what it still needs (`evidence`): for example, that `K` and `M` are the right model,
or that the input ranges cover the real values.
