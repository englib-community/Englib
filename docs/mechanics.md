# Englib for mechanics

You size a shaft, check a bolted joint, look for resonance, or run a finite element model. This guide shows how to have
such results **proved**: for every load, every size within its tolerance and every speed in the ranges that you choose.

It is for people who know mechanics. You need a little Python. You do not need to know Lean, or any logic.
Each subject starts with an example that you can solve by hand. A more realistic one follows.

**Three ways to read it**

| You have | Read |
|---|---|
| 10 minutes | sections [1](#1-the-problem) to [5](#5-when-the-claim-is-false) |
| an hour, as an engineer | then the parts B, C and D that concern you, and [30](#30-limits) |
| an hour, as a researcher | then [17](#17-several-masses-is-any-frequency-missing) to [27](#27-results-that-others-can-check) |

## Contents

**A. Start here**: [1 The problem](#1-the-problem) ·
[2 What is proved, and what is not](#2-what-is-proved-and-what-is-not) ·
[3 Install](#3-install) ·
[4 A first proof: a rod that is pulled](#4-a-first-proof-a-rod-that-is-pulled) ·
[5 When the claim is false](#5-when-the-claim-is-false) ·
[6 How it works](#6-how-it-works)

**B. Strength**: [7 A gearbox shaft](#7-a-gearbox-shaft) ·
[8 Stresses from a finite element program](#8-stresses-from-a-finite-element-program) ·
[9 Fits and bolts](#9-fits-and-bolts) ·
[10 Loads that repeat: fatigue](#10-loads-that-repeat-fatigue) ·
[11 A crack that grows](#11-a-crack-that-grows)

**C. Contact, and loads that come and go**: [12 A ladder against a wall](#12-a-ladder-against-a-wall) ·
[13 Holding a part, and an arch without mortar](#13-holding-a-part-and-an-arch-without-mortar) ·
[14 Loads that come and go](#14-loads-that-come-and-go)

**D. Motion and vibration**: [15 One mass on a spring](#15-one-mass-on-a-spring) ·
[16 Near a resonance](#16-near-a-resonance) ·
[17 Several masses: is any frequency missing?](#17-several-masses-is-any-frequency-missing) ·
[18 A shaft that spins](#18-a-shaft-that-spins) ·
[19 A pendulum: the true motion, not the computed one](#19-a-pendulum-the-true-motion-not-the-computed-one) ·
[20 A mechanism that turns](#20-a-mechanism-that-turns) ·
[21 Forces in the pins: the peak between two steps](#21-forces-in-the-pins-the-peak-between-two-steps) ·
[22 Real parts and a wanted path](#22-real-parts-and-a-wanted-path)

**E. For researchers**: [23 How wrong is my finite element model?](#23-how-wrong-is-my-finite-element-model) ·
[24 Does the scale model tell the truth?](#24-does-the-scale-model-tell-the-truth) ·
[25 A law found in measurements](#25-a-law-found-in-measurements) ·
[26 A model and a few real tests](#26-a-model-and-a-few-real-tests) ·
[27 Results that others can check](#27-results-that-others-can-check)

**F. In practice**: [28 In the daily work of an office](#28-in-the-daily-work-of-an-office) ·
[29 Which check do I need?](#29-which-check-do-i-need) ·
[30 Limits](#30-limits) ·
[31 Common questions](#31-common-questions) ·
[32 Words](#32-words)

---

# A. Start here

## 1 The problem

A steel rod, 20 mm thick, is pulled with 60 to 75 kN. The turned diameter is 20 ± 0.1 mm. Is the stress always at most
250 N/mm²?

You can calculate the nominal case: 223 N/mm². You can add the worst corner: 241. For a rod that is enough,
because you *know* that the worst case is a corner. Now take a machine near a resonance:

![The peak of a resonance lies between the corners](mechanics-guide/corner-or-peak.svg)

At both ends of the speed range the vibration is below the limit. In between, it is not. A corner check, or a few
simulations, can miss this. With five or ten uncertain inputs, nobody can try everything.

Englib gives another kind of answer. It says that the claim holds for **every** value in the ranges, and this is
not tested: it is **proved**, as a theorem is proved in mathematics. Or it gives you values that break the claim.

There is a second problem. Programs round numbers, and programs have errors. Englib does not trust the
program that made a result. It checks the result again, with exact fractions.

## 2 What is proved, and what is not

![What is proved, and what stays the engineer's task](mechanics-guide/claims.svg)

- **Proved**: the calculation. If the stress is `F / A`, it stays below the limit for all values in the ranges.
- **Proved**: the result of your program. The displacements really solve the equations of your model.
- **Not proved**: that the model fits. Is the load right? Is the material linear? Is the support really rigid?
- **Not proved**: that the real machine is safe. This needs standards, tests, and you.

> Englib checks the calculation, so that you have more time for the questions that only an engineer can answer.

## 3 Install

You need Python 3.10 or later. In a terminal:

```bash
pip install "englib-cert[numpy,check]"
```

This installs the Python packages and the checker, a program of a few megabytes. The newest functions of this guide need the
next release; until then, use the [development version](tutorial.md#1-install).

**Units.** Englib works with plain numbers. Choose one set of units and keep it. This guide uses N and mm for
strength (so stresses are in N/mm², which is MPa), and N, m, kg and s for motion. All data are invented.

## 4 A first proof: a rod that is pulled

![A rod in tension, and its stress](mechanics-guide/rod.svg)

Write the formula of the stress as a normal Python function. Then say above it what must be true:

```python
import numpy as np
import englib

@englib.proved(F=(60e3, 75e3), d=(19.9, 20.1),
               ensures=lambda s: s <= 250)
def stress(F, d):
    """Stress in a round rod: force F in N, diameter d in mm."""
    return 4 * F / (np.pi * d**2)

print(round(stress(70e3, 20), 1), "N/mm²")
```

```text
222.8 N/mm²
```

**Read the code.** The force goes from 60 to 75 kN, the diameter from 19.9 to 20.1 mm. The part after `ensures` is the
**claim**: the stress `s` is at most 250 N/mm². You choose this limit. Englib does not choose it for you.

**What happened?** At the first call, Englib proved the claim for every force and every diameter in the two ranges.
Then the function gave its result, as always. *If the claim is true, nothing else happens.*

**The proof also guards the function.** Somebody uses it for a thinner rod. Nothing was proved for that, so the call
stops:

```python
try:
    stress(70e3, 18)
except englib.OutsideProof as e:
    print(e)
```

```text
d = 18 is outside the proved range, 19.9 to 20.1: nothing is proved for this call
```

## 5 When the claim is false

What if the force can reach 80 kN?

```python
def pulled(F, d):
    return 4 * F / (np.pi * d**2)

try:
    englib.prove(pulled, lambda s: s <= 250,
                 F=(60e3, 80e3), d=(19.9, 20.1))
except englib.Disproved as e:
    print(e.counterexample)
    print("A fix" + str(e).split("A fix")[1])
```

```text
{'F': 80000.0, 'd': 19.9}
A fix that passes the check: keep F at 77730 or less (now up to 80000).
```

**Read the answer.** The claim is **false**, and Englib says where: the largest force on the thinnest rod. It also gives
a change that works. (`englib.prove` does the same as `englib.proved`, once, without guarding a function.)

Three answers are possible, and they are different:

| Answer | Meaning |
|---|---|
| nothing happens | the claim is **proved** |
| `Disproved` | the claim is **false**. You get the values that break it |
| `NotProven` | Englib found **no proof**. The claim may be true or false |

The last two stop your program, so that you cannot miss them.

## 6 How it works

![From your calculation to a proved answer](mechanics-guide/pipeline.svg)

1. Your calculation is done with any tool. Nobody has to trust it.
2. Englib writes a **certificate**: a small file with the claim, and the numbers that show why it is true.
3. The checker, `englib-check`, calculates again with exact fractions. It says "proved", or it says what is wrong.

Why trust the checker? Its rules are proved in [Lean](https://lean-lang.org), a program that verifies mathematical
proofs, used by mathematicians. The theorem says: *if the checker accepts, the claim is true.* So a mistake in your
program can cause a refusal. It cannot cause a false "proved".

**Finding is hard, checking is easy.** This is the idea behind everything here. To *find* the forces in a
structure, a residual stress or a mechanism needs a solver, and may take long. To *check* them, a few exact
multiplications are enough. You will meet this again and again: a guess from any program, and a short proof that it is right.

You will see two styles:

- **the short way**, `englib.…`, for formulas and for results from numpy and scipy;
- **the long way**: a function that ends in `_certificate` writes the certificate for one kind of problem, and
  `englib.require` checks it. If it is not proved, you get an exception, as before.

---

# B. Strength

## 7 A gearbox shaft

**By hand first.** A shaft carries a bending moment `M` and a torque `T`. At its surface, the bending stress is
`32 M / (π d³)` and the shear stress `16 T / (π d³)`. With von Mises, the two together must stay below the allowed stress:

`√(σ² + 3 τ²) ≤ σ allowed`

**The real one.** A shaft of a small gearbox has three sections that matter:

![A gearbox shaft with its bending moment and torque](mechanics-guide/shaft.svg)

A gear pushes with 4000 N in the middle, and the torque is 250 Nm. The steel yields at 355 N/mm², and we want a safety
factor of 2:

```python
from fractions import Fraction as F
from englib_cert import shaft_strength_certificate

def shaft(seat):
    """The shaft with a gear seat of this diameter (N, mm)."""
    sections = [
        {"name": "gear seat", "outer": seat,
         "bending": 2000 * 150, "torque": 250_000},
        {"name": "shoulder", "outer": 35,
         "bending": 2000 * 50, "torque": 250_000},
        {"name": "coupling end", "outer": 32, "inner": 10,
         "bending": 0, "torque": 250_000}]
    return englib.require(
        shaft_strength_certificate(sections, allowed=F(355, 2)))

print(shaft(40).summary)
try:
    shaft(25)
except englib.NotProven as e:
    print(e)
```

```text
von Mises stress within the allowed 177.5 at every point of 3 sections; the worst reaches about 38.3%
shaft-strength: sections[0] (gear seat): the von Mises stress reaches about 135.9% of the allowed 177.5 at the surface. An outer diameter of 27.690 (inner diameter and loads unchanged) would pass
```

**Read the answer.** With 40 mm at the gear, every point of the three sections is below the allowed stress, also
inside the shaft. With 25 mm it is not, and you get the diameter that would do.

**Not covered.** The notch at the shoulder, where the stress is higher, and repeated loads: a turning shaft bends
back and forth at each turn. See section [10](#10-loads-that-repeat-fatigue).

## 8 Stresses from a finite element program

**Question.** Your program gives the stresses at a hundred thousand points, for some load cases. Is every point strong enough, for
**every** combination of the loads?

![A plate with a hole, pulled in two directions: together, and one against the other](mechanics-guide/hole.svg)

**By hand first.** A wide plate has a round hole. It can be pulled or pushed along x and along y, with up to 100 N/mm² each,
independently. From the books: a pull along x alone gives **300** at the top of the hole and **−100** at its side. A pull along y
gives the same, exchanged.

- Both pull: `300 − 100 = 200` at both points.
- One pulls, the other pushes: `300 + 100 = 400`.

Whoever calculates only "both loads at their largest" sees 200, half of the truth.

```python
from englib_cert import stress_field_certificate

# one row per point: stress along x, along y, and shear (N/mm²)
along_x = [[300, 0, 0], [0, -100, 0]]     # top of the hole, side
along_y = [[-100, 0, 0], [0, 300, 0]]

def plate(limit, factors):
    """Von Mises stress at each point, for all factors in the range."""
    return englib.require(stress_field_certificate(
        "von-mises", {"pull x": (along_x, factors),
                      "pull y": (along_y, factors)},
        limit=limit, components=("xx", "yy", "xy")))

print(plate(355, (1, 1)).summary)
try:
    plate(355, (-1, 1))
except englib.NotProven as e:
    print(e)
```

```text
2 points, 2 load cases, every factor in its range; at most 0.563381 of the limit: von Mises stress 200 (limit 355), at point 0 with the factors pull x 1, pull y 1
stress-field: von Mises stress 400 (limit 355): 1.126761 times the limit at the worst of 2 points above it (of 2): point 0 with the factors pull x -1, pull y 1. Fix: a limit at least 1.13 times as high, or every load case multiplied by at most 0.887
```

**Read the answer.** The first line is the single combination, and it is fine. The second question has all combinations in it, and
the answer names the point and the factors that break the limit.

**The real one** is the same call with the arrays of your program: all six stresses, and as many points as you have. A million points take
about 17 seconds on one processor core. Other limits are there for brittle materials (`"principal"`), for soils and concrete (`"drucker-prager"`), and the
older rule of Tresca ([page](kinds/stress-field.md)).

**Not covered.** Whether the stresses are right: the mesh, the supports, and sharp corners, where a finer mesh gives ever
higher values. For the error of the mesh, see section [23](#23-how-wrong-is-my-finite-element-model).

## 9 Fits and bolts

**Does the bearing always slide on the shaft?** Every part is made a little too large or too small. `H7/g6` on a
drawing means a small gap, `H7/p6` means that the shaft must be pressed in. For *any* pair of parts within
the limits:

![Two fits at 40 mm: always a gap, or always an overlap](mechanics-guide/fits.svg)

```python
from englib_cert import fit_certificate

slide = fit_certificate(40, "H7/g6", min_clearance=5, max_clearance=60)
press = fit_certificate(40, "H7/p6", max_clearance=0)
for fit in (slide, press):
    print(englib.require(fit).summary.split(";")[0])
```

```text
H7/g6 at 40 mm: gap 9 to 50 µm, so the parts always slide
H7/p6 at 40 mm: overlap 1 to 42 µm, so the shaft must always be pressed in
```

**Do four bolts hold the cover?** `M12` and `8.8` are names from the shop. The checker knows the sizes and strengths
behind them:

```python
from englib_cert import bolts_certificate

cover = bolts_certificate(thread="M12", cls="8.8", count=4,
                          load=80_000, safety_factor=2)
print(englib.require(cover).summary)
```

```text
4 × M12 class 8.8 hold 107000 N; the load uses 74.2%
```

**Not covered.** The preload, the bending of the bolts and the loosening by vibration. For a chain of dimensions with
tolerances, see [`tolerance`](kinds/tolerance.md).

## 10 Loads that repeat: fatigue

**Question.** A paper clip does not break when you bend it once. It breaks after ten times. How long does a part live
under loads that come back?

![A history of stress, and the two cycles in it](mechanics-guide/rainflow.svg)

**By hand first.** The stress in a bracket goes 0, 100, 20, 80, 0 N/mm², a million times.

1. **Count the cycles.** One large cycle goes from 0 to 100. A smaller one inside it goes from 20 to 80, so its range is 60. This way of counting has
   a name: *rainflow*.
2. **Read the curve.** For this welded detail, a range `S` is survived `2·10¹² / S³` times: 2 million times for 100, about 9.3 million times for 60.
3. **Add the shares.** `1 / 2 + 1 / 9.26 = 0.61`. Less than 1: the bracket lives.

```python
from englib_cert import fatigue_history_certificate

detail = {"stress": "range", "constant": 2 * 10**12, "slope": 3,
          "range": [40, 400]}

def bracket(low, high):
    """The stress may be wrong by a factor from low to high."""
    return englib.require(fatigue_history_certificate(
        [0, 100, 20, 80, 0], detail, limit=1, repeats=10**6,
        scale=(low, high), unit="MPa"))

print(bracket("0.9", "1.1").summary)
try:
    bracket("0.8", "1.2")
except englib.NotProven as e:
    print(e)
```

```text
5 loads, 1 full cycle and 2 half cycles in each of 1000000 repeats; damage at most 0.809248, limit 1 for every scale from 0.9 to 1.1; the limit allows 1235715 repeats
fatigue-history: the damage 1.050624 is above the limit 1 (5.1% too high). Fix: at most 951815 repeats, or loads or a scale multiplied by at most 0.983
```

**Read the answer.** If the stress is 10 % higher than you think, the bracket still lives. With 20 % it does not: 20 % more stress is
73 % more damage. This is why ranges matter so much in fatigue.

**The real one** is the force on a towing hitch, 1200 measured values ([`fatigue_history.py`](../examples/python/fatigue_history.py)), with a curve made of
points and with the effect of the mean stress. A record with a million values takes some seconds.

**Not covered.** The damages are added whatever their order (*Miner's rule*). This is a rule of thumb, not a law of nature. And the
curve must be the right one for your part.

## 11 A crack that grows

**Question.** The inspection can miss a crack of 0.1 mm. How many loads until it is dangerous?

![The size of the crack against the number of loads](mechanics-guide/crack.svg)

A crack grows a little with each load, and faster when it is longer. *Paris' law* says how much: `C (ΔS √(π a))³` for each load. **By hand**, for
this law, the number of loads from the size `a₀` to the size `a₁` is

`2 (1/√a₀ − 1/√a₁) / (C ΔS³ π^1.5)`

With `C = 10⁻¹¹`, a stress range of 950 N/mm², and a crack from 0.1 to 2.5 mm, this gives **3351** loads.

```python
from englib_cert import crack_growth_certificate

def plate(loads):
    """Sizes in m, stresses in MPa."""
    return englib.require(crack_growth_certificate(
        1, stress_range=950, constant="1e-11", exponent=3,
        first_size="0.0001", critical_size="0.0025", cycles=loads))

print("3300 loads:", plate(3300).verdicts[0])
try:
    plate(3400)
except englib.NotProven as e:
    print("3400 loads:", e)
```

```text
3300 loads: size-within-limit
3400 loads: crack-growth: not proved: the critical size may be reached after 3338 cycles, fewer than the 3400 claimed, with the worst values of the ranges. Fix: at most 3338 cycles, a smaller first size, or, for a slightly better number, a smaller step than 0.005
```

**Read the answer.** For 3300 loads, the crack stays below 2.5 mm. This holds also if some of the loads are smaller.
For 3400, it is refused.

**The real one** is a crack at the edge of a strip, where the stress, the material and the first size are all known only within
ranges, and a finite width makes the crack grow faster ([`crack_growth.py`](../examples/python/crack_growth.py)).

**Not covered.** Very small cracks, which can grow faster than this law.

**Layers of fibres.** For parts of carbon or glass fibres, one check looks at every layer, at every height, for all loads in their
ranges ([`laminate`](kinds/laminate.md)).

---

# C. Contact, and loads that come and go

## 12 A ladder against a wall

**Question.** Somebody climbs a ladder. Does it slip?

![A ladder with a person at the top, and the forces on it](mechanics-guide/ladder.svg)

**By hand first.** The ladder is 5 m long, its foot is 3 m from the wall, and it reaches 4 m high. It weighs 200 N, the
person 800 N. The wall is smooth. With the person at the top, take moments about the foot:

`4 N = 200 · 1.5 + 800 · 3`, so the wall pushes with `N = 675` newtons.

The floor must push back with 675 N by friction, and it carries 1000 N. So the friction coefficient must be at least
**0.675**.

```python
from englib_cert import Contact, friction_contact_certificate

def ladder(mu):
    """The ladder with this friction at the floor; the wall is smooth."""
    foot, top = (3, 0), (0, 4)
    contacts = [
        Contact("floor", "ladder", normal=(0, 1), friction=mu, points=[foot]),
        Contact("wall", "ladder", normal=(1, 0), friction=0, points=[top])]
    weight = ("ladder", (1.5, 2), (0, -200))
    loads = {"person at the foot": [weight, ("ladder", foot, (0, -800))],
             "person at the top": [weight, ("ladder", top, (0, -800))]}
    return englib.require(
        friction_contact_certificate(["ladder"], contacts, loads))

print("0.68:", ladder("0.68").verdicts[0])
try:
    ladder("0.67")
except englib.NotProven as e:
    print("0.67:", str(e).split("'")[1])
```

```text
0.68: can-balance
0.67: cannot-balance
```

**Read the answer.** With a friction of 0.68, forces that hold the ladder exist: for the person at the foot, at the top, and
**everywhere in between**. The loads that can be held have no holes, so two positions are enough. With 0.67, there are **no** forces that can
hold it, whatever they are. It must slip. This is proved with a small imagined movement: the foot slides out, the top comes
down, and the weights do more work than friction can take.

**Be careful with the word "can".** For rigid bodies, statics answers only half of the question:

- *cannot balance* is final: the ladder slips;
- *can balance* means that it **can** stay. Take a block that just touches two walls. If the walls squeeze it, it stays. If they do not, it
  falls. Nothing in the drawing tells you which. The page [`friction-contact`](kinds/friction-contact.md) says more
  about this, with sources.

## 13 Holding a part, and an arch without mortar

**A part on a milling machine** rests on three supports and three stops, and two clamps press on its top. The tool pushes with up to
400 N in every direction, along the whole cut. How hard must the clamps press?

![A part held by supports, stops and clamps](mechanics-guide/fixture.svg)

By hand, this is a problem with six contacts in space, friction cones and 16 load cases. The example
[`friction_fixture.py`](../examples/python/friction_fixture.py) does it with the same function as the ladder. The answer is
proved from both sides: 1375 N on each clamp is enough for **every** cutting force and place in the ranges, and with 1312 N there are
forces that nothing can hold.

The same example asks if a robot hand holds a jar. With three fingers, every force and every turn in every direction can be held. With two, the
jar can turn between them.

**An arch of stones** needs no mortar, if it is thick enough. How thick? This question is 300 years old:

![The thinnest arch that can stand, with its line of thrust](mechanics-guide/arch.svg)

The force passes from stone to stone along a line, the *line of thrust*. The arch can stand if the line fits inside
the stones. For a half circle, the known answer is a thickness of 0.1075 times the radius. Englib finds it from
the laws of contact alone, for 61 stones ([`friction_arch.py`](../examples/python/friction_arch.py)): at 0.1081 forces in balance exist, at
0.1073 there are none.

## 14 Loads that come and go

**Question.** A structure carries its load once, with a good margin. Now the load comes and goes a million times, or a pipe
heats up every morning. Does it still hold?

There is a surprise here. A ductile structure can fail under **repeated** loads that it carries easily once:

![The length of two bars, heated again and again, at two load levels](mechanics-guide/ratchet.svg)

- **It settles** (blue): it yields a little in the first days. The forces that stay inside then help it, and it is elastic
  for ever. Engineers say that it *shakes down*.
- **It creeps on** (orange): each cycle makes it a little longer, always the same way. It fails after some hundred
  cycles, although each single one is harmless. This is *ratcheting*.

**By hand first.** Two equal bars carry 9 kN together, and each yields at 10 kN. One of them is heated and cooled again
and again. If it could not stretch, this would give 12 kN. The elastic forces are `(4.5, 4.5)` when cold and `(−1.5, 10.5)` when hot. Now
**guess** a pair of forces `(r, −r)` that stays inside for ever, and look how far you can raise all loads together, by a factor `k`:

`4.5 k + r ≤ 10` and `10.5 k − r ≤ 10`, so `15 k ≤ 20`: the factor is **4/3**, with `r = 4`.

```python
from englib_cert import (ShakedownCorner, ShakedownPart,
                         shakedown_certificate)

def bar(name):
    """One of the bars: it carries a part of the load, up to 10 kN."""
    return ShakedownPart(name, equilibrium=[{0: 1}], flexibility=[[1]],
                         limits=[([1], 10), ([-1], 10)])

days = [ShakedownCorner("cold", load=[9]),
        ShakedownCorner("hot", load=[9], imposed={"heated": [12]})]

def every_day(factor):
    return englib.require(shakedown_certificate(
        [bar("heated"), bar("other")], days, required=factor))

print("1.2 times:", every_day("1.2").verdicts[0])
try:
    every_day("1.5")
except englib.NotProven as e:
    print("1.5 times:", str(e).split("'")[1])
```

```text
1.2 times: shakes-down
1.5 times: no-shakedown
```

**Read the answer.** At 1.2 times the loads, the bars settle, and there is even a limit for all the plastic work that they can ever do, after ten
cycles or ten million. At 1.5 times, they never stop yielding. Yet the *load* is then only 13.5 kN, on a pair of bars that breaks at 20.

**Why is this hard to find with a simulation?** You would have to simulate every order of the loads, for ever. The proof
needs one guess, and no simulation: the forces that stay inside. This is Melan's theorem, of 1938.

**The real one.** The portal frame of a crane ([`shakedown_portal.py`](../examples/python/shakedown_portal.py)) carries 1.58 times its loads once. For loads that come
and go in any order, it is only **1.36**.

**Not covered.** Fatigue under the elastic cycles that remain, hardening, and buckling.

---

# D. Motion and vibration

## 15 One mass on a spring

**By hand first.** A mass of 10 kg on a spring of 40 000 N/m swings `√(k/m) / 2π = 10.07` times per second. This is its
**natural frequency**. But the spring is 40 000 ± 1000 N/m, and the mass 10 ± 0.2 kg. A motor beside it turns at 9.4 Hz. Is
the mass always at least 0.3 Hz away?

```python
@englib.proved(k=(39e3, 41e3), m=(9.8, 10.2),
               ensures=lambda f: f >= 9.7)
def frequency(k, m):
    """Natural frequency in Hz; k in N/m, m in kg."""
    return np.sqrt(k / m) / (2 * np.pi)

print(round(frequency(40e3, 10), 2), "Hz")
```

```text
10.07 Hz
```

Proved: for every spring and every mass in the ranges, the frequency is at least 9.7 Hz.

## 16 Near a resonance

**Question.** A machine of 100 kg stands on springs with a damper. It is not perfectly balanced: the unbalance `u` shakes
it more, the faster it turns. It runs between 80 and 120 rad/s. Does it ever shake by more than 0.65 mm?

The amplitude is `u ω² / √((k − m ω²)² + (c ω)²)`. This is the curve of section 1. The peak is near 100 rad/s,
inside the range, and nobody knows exactly where, because `k`, `m` and `c` are uncertain too:

```python
def amplitude(u, k, m, c, w):
    """Amplitude in m, at the speed w in rad/s."""
    return u * w**2 / np.sqrt((k - m * w**2)**2 + (c * w)**2)

machine = dict(u=(9e-3, 11e-3), k=(950e3, 1050e3), m=(95, 105),
               c=(1800, 2200), w=(80, 120))
print("0.65 mm:", englib.within(amplitude, high=0.65e-3, **machine).ok)
try:
    englib.within(amplitude, high=0.60e-3, **machine)
except englib.Disproved as e:
    x = e.counterexample
    print(f"0.60 mm: false, at {x['w']:.1f} rad/s it is"
          f" {1000 * amplitude(**x):.3f} mm")
```

```text
0.65 mm: True
0.60 mm: false, at 106.0 rad/s it is 0.645 mm
```

**Read the answer.** The limit of 0.65 mm holds for **every** speed and for every spring, mass, damper and unbalance in the
ranges. For 0.60 mm, Englib finds the speed at which the peak is too high. It is not a corner of the ranges.

**A larger machine, and a small part on it.** The amplitude has no short formula here: a pump of 1200 kg stands on springs, and an
instrument box of 4 kg hangs on it with a bracket. The pump has a small unbalance and runs anywhere between 10 and
50 turns per second. How strongly is the box shaken?

![The shaking of the box, calculated at every whole number of turns, and in truth](mechanics-guide/narrow-peak.svg)

The peak is very narrow. Somebody who calculates at 10, 11, 12, … Hz does not see it:

```python
from englib_cert import frequency_response_certificate, response_amplitude

M = [[1200, 0], [0, 4]]                                  # kg
K = [[3e6 + 147e3, -147e3], [-147e3, 147e3]]             # N/m
C = [[12008, -8], [-8, 8]]                               # N s/m
unbalance = {"name": "unbalance", "acceleration": [0.02, 0]}     # kg m
box = {"name": "box", "acceleration": [0, 1]}            # what we limit

tried = max(response_amplitude(M, C, K, unbalance, box, f)
            for f in range(10, 51))
print(f"tried at 41 speeds: at most {tried:.0f} m/s²")

def shaken(limit):
    return englib.require(frequency_response_certificate(
        M, C, K, band=(10, 50), unit="Hz", loads=[unbalance],
        outputs=[{**box, "limit": limit}], samples=41))

print("80:", shaken(80).verdicts[0])
try:
    shaken(40)
except englib.NotProven as e:
    print("40:", e)
```

```text
tried at 41 speeds: at most 22 m/s²
80: response-within-limits
40: frequency-response: output "box" under load "unbalance" reaches 61.602882 at 30.565542 Hz, above its limit 40
```

**Read the answer.** The limit of 80 m/s² holds at every speed, not only at those that somebody tried. For 40, the answer names the
speed of the peak. The same check works for large matrices, for a floor that shakes, and for springs known only within a range
([page](kinds/frequency-response.md)).

**Not covered.** The minutes when the machine starts, and springs that are not linear.

## 17 Several masses: is any frequency missing?

**Question.** A real machine has many natural frequencies. A program that searches for them can overlook one, and
that one may be the one that hurts.

![Three masses on springs, and their natural frequencies](mechanics-guide/three-masses.svg)

```python
M = np.diag([200.0, 100.0, 50.0])                       # kg
K = 1e6 * np.array([[3.0, -1.5, 0.0],
                    [-1.5, 2.5, -1.0],
                    [0.0, -1.0, 1.0]])                   # N/m
found = englib.frequencies(K, M, avoid=[(24, 26)])      # a motor
for line in found.summary.split("; ")[:3]:
    print(line)
```

```text
frequency 1 in [9.201678, 9.201697) Hz
frequency 2 in [20.722684, 20.722727) Hz
frequency 3 in [31.712996, 31.713061) Hz
```

**Read the answer.** Each frequency is caught between two close numbers. And they are **counted**: the checker proves
that these are the first, the second and the third, and that there is no other one. None is between 24 and 26 Hz, where the motor turns.

**How can one count without searching?** An old theorem of Sylvester. Take `K − ω² M` and eliminate as for a linear
system. The number of negative pivots is the number of natural frequencies below `ω`. With exact fractions,
the count is certain.

## 18 A shaft that spins

**Question.** At which speeds does a spinning shaft shake itself? These are its *critical speeds*, and a machine must not run there.

![A disc that tilts on its spinning shaft, and its whirl frequencies](mechanics-guide/campbell.svg)

One might think: find the natural frequency at rest, and avoid that speed. For a disc that can tilt, this is **wrong**. A spinning disc
resists tilting, like a toy top. So the frequency changes with the speed.

**By hand first.** A disc tilts on a shaft of stiffness 30,000 Nm/rad. Its inertia is 1 kg m² for tilting and 2 kg m² for spinning.

- At rest it swings at `√(30000 / 1) = 173` rad/s.
- Spinning at the speed `Ω`, a whirl against the rotation is critical when `30000 = Ω² (1 + 2)`: at **100 rad/s**.
- A whirl with the rotation would need `30000 = Ω² (1 − 2)`. The right side is negative: it is **never** critical.

So the number found at rest, 173, is not a critical speed at all. The true one is at 100.

```python
from englib_cert import critical_speeds_certificate

def rotor(*claims):
    """The disc: inertia for tilting, for spinning, stiffness."""
    return englib.require(critical_speeds_certificate(
        [[1]], [[2]], [[30_000]], claims, unit="rad/s"))

print(rotor({"whirl": "backward", "upTo": 1000},
            {"whirl": "forward", "clear": [0, 1000]}).summary)
try:
    rotor({"whirl": "backward", "clear": [80, 120]})
except ValueError as e:
    print("80 to 120:", e)
```

```text
every backward critical speed up to 1000.000000 rad/s lies in [99.900000, 100.101000], and each of these holds one; no forward critical speed from 0.000000 to 1000.000000 rad/s
80 to 120: a critical speed (backward) lies near 100 rad/s, between 80 and 120
```

**Read the answer.** Up to 1000 rad/s, all critical speeds against the rotation lie in one narrow range around 100, and **none was
missed**. With the rotation there is none.

**The real one.** A fan of 40 kg sits at the end of a shaft, on two bearings. Their stiffness is known only between 30 and 60 MN/m
([`critical_speeds.py`](../examples/python/critical_speeds.py)). It is proved that no speed from 2000 to 2700 turns per minute is
critical, for **every** stiffness in this range. Yet at rest the fan swings about 2300 times per minute. With the simple rule, one would
forbid the good range.

**Not covered.** Damping, and shafts that become unstable in their oil film.

## 19 A pendulum: the true motion, not the computed one

**Question.** A crane carries a load on a rope of 1 m, at first 1 radian (57°) to the side. Does it ever swing back beyond
0.95 radian on the other side?

For large angles there is no simple formula. You simulate. But a simulation goes in steps, and each step makes a small
error. How far is the computed path from the **true** motion?

![A tube around the computed path holds the true motion](mechanics-guide/tube.svg)

Englib proves that the true motion stays in a thin tube around the computed path. Then it checks the limits for the whole tube:

```python
from scipy.integrate import solve_ivp

def pendulum(t, y):
    """Angle and speed; the air slows it down a little."""
    return [y[1], -9.81 * np.sin(y[0]) - 0.2 * y[1]]

path = solve_ivp(pendulum, (0, 5), [1.0, 0.0], max_step=0.01,
                 rtol=1e-9, atol=1e-9)
swing = englib.ivp(pendulum, path, names=["angle", "speed"],
                   low=[-0.95, None], high=[1.01, None])
print(swing.summary.split(" (")[0])
```

```text
every true solution stays within 0.004293464 of the path in every value
```

**Read the answer.** The true motion is never more than a few thousandths of a radian from the computed one, and it stays
between −0.95 and 1.01, at **every** moment of the 5 seconds.

**Not covered.** The rope is taken as stiff and the friction as proportional to the speed. That is the model.

## 20 A mechanism that turns

**Question.** A motor turns a crank, and rods move a lever. Does it go round without blocking, at **every** angle?

![A four-bar linkage, and the path of the middle of its rod](mechanics-guide/four-bar.svg)

**By hand first.** The crank is 1 long, the rod 5, the lever 5, and the two pivots are 7 apart. The *transmission angle*, between rod and
lever, tells how well the rod pushes. Near 0° or 180° it blocks. It is at its limits when the crank points to the other pivot, or away from it. The
distance to bridge is then 6 or 8, and the law of cosines gives `cos = ±0.28`: the angle stays between **73.7° and 106.3°**.

```python
from englib_cert import linkage_certificate

def four_bar(smallest_angle):
    return englib.require(linkage_certificate(
        points=[{"name": "A", "fixed": [0, 0]},
                {"name": "D", "fixed": [7, 0]},
                {"name": "B", "around": "A", "at": [1, 0]},
                {"name": "C", "start": [4, 4]}],
        links=[("B", "C", 5), ("C", "D", 5)],
        limits=[{"name": "transmission angle", "type": "angle",
                 "points": ["B", "C", "D"], "min": smallest_angle}]))

print(four_bar(73).summary)
```

```text
the loops close over a full turn of the crank, and back to the start, on one continuous branch without a singular position; every limit kept: transmission angle seen from 73.739791 to 106.260208; 11 pieces
```

**Read the answer.** There is **one** smooth motion for the whole turn. The rods keep their length, the mechanism cannot jump
to its other position, and the angle is never below 73°.

**The real one** is a windscreen wiper with two loops ([`linkage.py`](../examples/python/linkage.py)): both levers turn, and the tip of
the wiper stays inside the window and away from the other pivot. With a lever that is too short, the crank blocks, and the answer
names the angle.

**The textbook rules** are theorems in Englib too, for any lengths: Grashof's rule (which link can turn all around), Freudenstein's
equation, and the dead positions. The check above needs none of them: it also works for two loops, sliders and guides.

**Not covered.** Play in the pins, and rods that hit each other, unless you ask for that distance. Forces are in section 21,
tolerances in section 22.

## 21 Forces in the pins: the peak between two steps

**Question.** What must the pins and the motor of a small compressor bear, at **every** angle and at every speed from 1400 to 1500 rpm?

![The force in the crank pin of a compressor, and the calculated points](mechanics-guide/pin-force.svg)

**By hand first.** A crank of 50 mm turns at 100 rad/s. A rod of 200 mm moves a piston of 2 kg. At 0° all lies on one line, and the piston has the
acceleration `ω² r (1 + r/l) = 500 · 1.25 = 625` m/s². So the pin bears `2 · 625 =` **1250 N**.

```python
from englib_cert import linkage_forces_certificate

def crank_pin(newtons):
    return englib.require(linkage_forces_certificate(
        points=[{"name": "O", "fixed": [0, 0]},
                {"name": "A", "around": "O", "at": [0.05, 0]},
                {"name": "B", "start": [0.25, 0]}],
        links=[("A", "B", 0.2)], start_within=0.001,
        guides=[{"point": "B", "through": [0, 0], "direction": [1, 0]}],
        speed=100, unit="rad/s",
        bodies=[{"name": "crank", "points": ["O", "A"]},
                {"name": "rod", "points": ["A", "B"]},
                {"name": "piston", "slides": "B", "mass": 2}],
        force_limits=[{"name": "crank pin", "type": "pin-force",
                       "body": "rod", "point": "A", "max": newtons}]))

print(crank_pin(1251).summary)
```

```text
at every angle of the crank, at 100 rad/s, the forces in the pins and guides and the torque exist, are unique and keep every limit; nearest to its limit seen: crank pin 1235.42102 at 7.152668°
```

**Read the answer.** 1251 N is enough at every angle. A pin good for 1249 N is refused. The value "seen" is only the largest at the few angles
that the message looks at, so it can be below the true maximum of 1250 N. The proof is about the limit, and covers all angles.

**The real one** is the compressor of the drawing ([`linkage_forces.py`](../examples/python/linkage_forces.py)): masses, weight, and the push of the
gas. When the valve opens, the pressure jumps for an instant. A calculation every 5° finds at most **1666 N**. The true
maximum is **2131 N**, between two of its steps. Englib refuses a pin for 2000 N and names the angle, and proves 2200 N. The push of the gas
is an example, not a measurement.

**What is proved.** The accelerations are the true derivatives of the motion, and the equations of Newton and Euler have exactly one solution at every angle.

**Not covered.** Friction, play, bending of the parts, and a crank whose speed changes during the turn.

## 22 Real parts and a wanted path

**Question.** No crank is exactly 50 mm long. Does the mechanism still do its work when each length is a little wrong?

**By hand first.** The crank is 50 ± 0.1 mm and the rod 160 ± 0.2 mm. The piston goes from `160 − 50 = 110` to `160 + 50 = 210` mm. With the worst
lengths, it is 0.3 mm further on both sides: from **109.7 to 210.3** mm.

```python
def piston(farthest):
    return englib.require(linkage_certificate(
        points=[{"name": "centre", "fixed": [0, 0]},
                {"name": "pin", "around": "centre", "at": [50, 0],
                 "tolerance": 0.1},
                {"name": "piston", "start": [210, 0]}],
        links=[{"from": "pin", "to": "piston", "length": 160,
                "tolerance": 0.2}],
        guides=[{"point": "piston", "through": [0, 0], "direction": [1, 0]}],
        limits=[{"name": "stroke", "type": "position", "points": ["piston"],
                 "direction": [1, 0], "min": 109.68, "max": farthest}],
        start_within=1))

print(piston(210.32).summary)
```

```text
the loops close over a full turn of the crank, and back to the start, for all lengths and places within their tolerances, on one continuous branch without a singular position; every limit kept: stroke seen from 110 to 210; 32 pieces
```

**Read the answer.** The limits hold for **every** mechanism within the tolerances, not only for the drawing. With 210.25 mm it is refused.

**A wanted path.** Some four-bar linkages draw a nearly straight line. This one passes exactly through three points of the line:

![A four-bar linkage that draws a nearly straight line, and its error](mechanics-guide/straight-line.svg)

A check at these three angles finds no error at all. The true error is up to 0.0098, between them. Englib proves "never more than 0.01 from
the line", and refuses 0.009 ([`coupler_curve.py`](../examples/python/coupler_curve.py)).

**Not covered.** Tolerances must be small, a few thousandths of the lengths. Near a position where the mechanism blocks, even small ones can be refused.
Forces are for the exact lengths only.

---

# E. For researchers

## 23 How wrong is my finite element model?

**Question.** The mesh is coarse. How far is the result from the exact solution of the equations of elasticity?

Usually one refines the mesh and looks if the result still changes. That is a good sign, not a proof. There is a
better way, known since the 1940s and rarely used:

![Two guesses catch the exact solution between them](mechanics-guide/two-guesses.svg)

- The finite element program gives **displacements** that fit together, but its stresses are not quite in balance.
- Take a second field of **stresses** that are exactly in balance.
- The exact solution lies between the two. Their distance is a **proved limit** of the error.

A cantilever plate, 400 × 100 mm, with a pressure on its top, on a coarse mesh of 32 triangles:

```python
from englib_cert import (elastic_fem, elastic_plane_stress,
                         elastic_tri_error_certificate, tri_grid)

xs = [F(50 * i) for i in range(9)]              # mm
ys = [F(50 * j) for j in range(3)]
nodes, triangles, outline = tri_grid(xs, ys)
edges = {}
for t, side in outline:
    a, b = (nodes[triangles[t][(side + k) % 3]] for k in (0, 1))
    if a[0] == b[0] == 0:
        edges[t, side] = {"fix": "xy"}          # held at the left
    elif a[1] == b[1] == 100:
        edges[t, side] = {"pressure": 1}        # N/mm² on the top
plate = dict(nodes=nodes, triangles=triangles, edges=edges,
             C=elastic_plane_stress(210_000, F(3, 10)))

u = elastic_fem(**plate)                        # the finite element result
proof = englib.require(elastic_tri_error_certificate(U=u, **plate))
print(proof.summary.split(", on ")[0].split("is ")[1])
```

```text
at most 3.789893406²
```

**Read the answer.** This number is a limit for the *energy* of the error, in N·mm for each millimetre of thickness. The
energy of the computed solution is 18.3, and the limit is 3.79² = 14.4. So this mesh is much too coarse, and you know **how** coarse, without calculating on a
finer one. The limit is safe on every mesh, also on a bad one.

There are such limits for bars, plates, triangles in the plane and bricks in space, see
[`elastic-tri-error`](kinds/elastic-tri-error.md) and [`elastic-brick-error`](kinds/elastic-brick-error.md). For any other
model, `englib.solve(K, f, u)` proves that `u` solves *your* equations `K u = f`, without the error of the mesh.

## 24 Does the scale model tell the truth?

**Question.** A load of 500 kg will hang from a crane on a rope of 8 m. In the laboratory you hang 0.2 kg on 0.5 m, and measure
1.42 s for one swing. What can you say about the crane?

The period `T` can depend on the length `L`, the gravity `g` and the mass `m`. Physics does not know about metres and seconds:
the law must be the same in any units. This leaves very little freedom:

```python
from englib_cert import pi_groups_certificate, similitude_certificate

quantities = [{"name": "T", "unit": "s"}, {"name": "L", "unit": "m"},
              {"name": "g", "unit": "m/s2"}, {"name": "m", "unit": "kg"}]
groups = pi_groups_certificate(quantities)
englib.require(groups)
print(groups["groups"][0]["exponents"])
```

```text
{'T': 2, 'L': -1, 'g': 1}
```

**Read the answer.** Only one combination without units exists: `T² g / L`. The mass is not in it. So **the
mass cannot matter**, and `T² g / L` is a fixed number for all pendulums that swing by the same angle. The checker proves
that this list of combinations is complete (Buckingham's theorem).

Now the laboratory speaks for the crane:

```python
crane = similitude_certificate(
    quantities, groups["groups"],
    model=dict(T="1.42", L="0.5", g="9.81", m="0.2"),
    prototype=dict(L=8, g="9.81", m=500), target="T",
    prediction="5.68")
print("proved:", englib.require(crane).ok)
```

```text
proved: True
```

The crane's load swings once in 5.68 s. If a quantity that matters is missing from your list, such as the friction, the proof cannot
know it. The list is your assumption.

## 25 A law found in measurements

**Question.** You push a rubber spring and measure its force at 21 positions. Which law do these data support?

![What a straight line cannot explain in the measurements of a spring](mechanics-guide/spring-law.svg)

A computer can always find *a* curve. A scientist wants the **simplest** one. Give the terms that the law may
have, and the error of the measurement:

```python
import random
from englib_cert import monomials, sparse_model_certificate

random.seed(1)
position = [F(i, 10) for i in range(-10, 11)]           # mm
force = [F(str(round(3 * float(x) + 0.5 * float(x)**3
                     + random.uniform(-0.01, 0.01), 3)))
         for x in position]                             # kN, "measured"

law = sparse_model_certificate(["x"], monomials(["x"], 3),
                               [[x] for x in position], force,
                               tolerance="0.02")
print(englib.require(law).summary)
```

```text
model 3.000186 x + 0.497329 x^3: within 0.02 at 21 points; no model with fewer than 2 of the 4 terms fits
```

**Read the answer.** Two statements are proved. The law is within 0.02 kN of all 21 measurements. And **no law with
fewer of these terms** is: a straight line is not enough, the spring gets stiffer. This second statement is what a
fit cannot give you.

**Not covered.** That the law holds between or beyond the measurements. For that, see the next section.

## 26 A model and a few real tests

Tests cost time and money. From three tests, and an assumption on how fast the error of your model can change,
Englib proves a limit for the error in the **whole** range. It also says where the next test helps most. This is
explained with a drawing in the [guide for civil engineers](civil-engineering.md#17-a-model-and-a-few-real-tests), and on the page
[`few-tests-validation`](kinds/few-tests-validation.md).

Before you test: [`design-of-experiments`](kinds/design-of-experiments.md) says what your plan of tests can find out, and
what it will confuse.

## 27 Results that others can check

A paper says "the peak is 0.645 mm". Can the reader check it? Usually only by doing all the work again.

Put the certificate beside the paper. Any reader can then check the result in seconds, without your program:

```bash
englib-check peak.json
```

Three habits help:

- save the certificate with your data: `proof.save("peak.json")`;
- say in the paper which claim was proved, and **what was assumed**: `print(englib.report())` lists both;
- give the version of Englib that you used.

Your own solver, in any language, can write certificates too: see [other languages](other-languages.md) and the
[certificate format](certificate-format.md).

---

# F. In practice

## 28 In the daily work of an office

![Proofs in the daily work of an office](mechanics-guide/workflow.svg)

You keep your way of working. You add the claims beside the calculation. When a load changes, you run it again. If a
claim is not true any more, the program stops. At the end, print the report:

```python
report = englib.report()
print(len(report.proved), "proved,", len(report.failed), "not proved")
for line in report.assumed[:3]:
    print("-", line)
```

```text
21 proved, 9 not proved
- the calculation in exact arithmetic: the rounding of the program that computes the formula is not covered
- the formula is the right model
- the input ranges cover the real values
```

The refused claims are the ones that this guide made false on purpose. The last lines are what the proofs **take for
granted**. Read them with a colleague: they are the questions that no program can answer for you.

**In tests:** `pytest --englib` runs every claim as a test. **In a machine:** the proof can travel with the
program, in C++, Rust, Java, TypeScript, Fortran or MATLAB. A call outside the proved range is then refused
([other languages](other-languages.md)).

## 29 Which check do I need?

![Your question, the check, and the section that explains it](mechanics-guide/chooser.svg)

If your problem is not there, look at [examples by problem](examples-by-problem.md). If you have a formula, you can
always start with `englib.proved`.

## 30 Limits

- **The model is yours.** Loads, supports, friction, damping and material laws are inputs. A proof about a wrong model
  is a proof about nothing useful.
- **Formulas.** `englib.proved` knows `+ - * / **`, roots, `exp`, `log`, the functions of angles, `min`, `max` and `abs`. With many
  inputs and wide ranges, a proof takes longer, and it may not be found.
- **Motion.** A few states over a limited time. A chaotic motion cannot be followed for long, by nobody.
- **Not there:** large deformations, impact, wear, damage that grows, fluid and structure together, contact in finite
  element models.
- **Standards.** No design standard is built in and approved. Use their numbers as inputs.

> A proved certificate means that the stated model and numbers meet the claim. It never means that a real machine is
> safe. See the [disclaimer](../DISCLAIMER.md).

## 31 Common questions

**Is this better than Monte Carlo simulation?** It answers another question. A million random samples say that a problem is
*rare*, if your random numbers are like the real ones. A proof says that there is *none* in the ranges, and needs no
probabilities. If you know good probabilities, use both.

**Is this interval arithmetic?** It is part of it. Interval arithmetic alone gives limits that are often much too wide.
Englib also uses slopes, cuts the ranges into pieces, and uses the theorems of mechanics: balance, energy,
duality. And the program that does it is itself proved.

**My solver has a tolerance of 10⁻⁶. Is that not enough?** The tolerance is about the *equations*, not about the
*answer*. If the equations are sensitive, a tiny error in one is a large error in the other. Englib gives a limit for the answer.

**Why "exact fractions"?** A computer stores 0.1 only approximately. Englib reads 0.1 as 1/10. So there is no rounding in
the check.

**Is it slow?** Most examples here take a fraction of a second. The pendulum takes some seconds. A claim beside
a function is proved once; after that, each call only compares the inputs with the ranges.

**Can I use it for a real project?** You can use it to check your calculations. The responsibility stays with the engineer
who signs, as with any other program.

**Do my data leave my computer?** No. **What does it cost?** Nothing: Englib is free and open source (Apache 2.0).

**I found an error, or a check is missing.** Please [tell us](https://github.com/englib-community/Englib/issues). An expert who
says "this model is misleading" helps as much as one who writes code.

## 32 Words

| Word | Meaning here |
|---|---|
| **claim** | a sentence that is true or false, such as "the stress is at most 180 N/mm² for all loads from 9 to 11 kN" |
| **range** | the smallest and the largest value that an input can have |
| **proved** | true for every value in the ranges, by a mathematical proof |
| **certificate** | a file with a claim and the numbers that show why it is true |
| **checker** | the program `englib-check`, which verifies certificates |
| **counterexample** | values for which a claim is false |
| **model** | the simplified picture of the machine that you calculate with |
| **von Mises stress** | one number for a state of stress, to compare with the strength of a ductile metal |
| **fit** | how much play, or how much overlap, two parts have when you put them together |
| **friction coefficient** | how much a contact can hold sideways, for each newton that presses it |
| **shakedown** | a structure yields a little at first, and is elastic for ever after |
| **ratcheting** | a structure gets a little longer at each cycle, and never stops |
| **natural frequency** | how many times per second something swings when you push it once and let go |
| **resonance** | a force that comes back at a natural frequency, so that the vibration grows large |
| **damping** | what takes energy out of a vibration |
| **mesh** | the small parts into which a finite element program cuts a body |
| **Lean** | the program that verified the proofs behind the checker |

More to read: [daily usage](daily-usage.md) (one line for each result of numpy and scipy),
[verification and validation for research](research-vv.md), and [the list of all checks](certificate-kinds.md).
