# Englib for civil engineers

You calculate a dam, a foundation, a frame. Englib checks the calculation for **every** case in the ranges that you
give, not only for the cases that you tried. Its answer is a proof, or the case that fails.

You do not need logic or mathematics for this guide, only the basics of structures. The examples are a few lines of
Python each; you can read the answers and skip the code.

| You have | Read |
|---|---|
| 5 minutes | sections [1](#1-englib-in-one-minute) to [4](#4-what-is-proved-and-what-stays-your-task) |
| 20 minutes | also [energy works](#b-energy-works) and [every day](#c-every-day). **You can stop there** |
| a question | the examples to [look up](#d-look-it-up), by part of the structure |

All data in this guide are invented. The answers shown are the real answers of Englib.

**A. The idea**: [1 Englib in one minute](#1-englib-in-one-minute) · [2 A first proof](#2-a-first-proof) ·
[3 When the claim is false](#3-when-the-claim-is-false) ·
[4 What is proved, and what stays your task](#4-what-is-proved-and-what-stays-your-task) ·
[5 Why you can trust the answer](#5-why-you-can-trust-the-answer)

**B. Energy works**: [6 A dam](#6-a-dam-how-far-may-the-uplift-rise) ·
[7 An offshore wind turbine](#7-an-offshore-wind-turbine-does-it-swing-with-the-rotor) ·
[8 A nuclear containment](#8-a-nuclear-containment-how-much-force-may-the-tendons-lose) ·
[9 A power plant](#9-a-power-plant-does-the-turbine-shake-its-foundation) ·
[10 A heavy lift](#10-a-heavy-lift) · [11 More checks for energy works](#11-more-checks-for-energy-works)

**C. Every day**: [12 When it helps](#12-when-it-helps) ·
[13 Results of a finite element program](#13-results-of-a-finite-element-program) ·
[14 Loads that act together](#14-loads-that-act-together) · [15 The record](#15-the-record) ·
[16 Design codes](#16-design-codes)

**D. Look it up**: [17 Column](#17-a-column) · [18 Truss](#18-a-truss) · [19 Frame](#19-a-frame-how-much-can-it-carry) ·
[20 Reinforced concrete](#20-reinforced-concrete) · [21 Footing and retaining wall](#21-footing-and-retaining-wall) ·
[22 Water network](#22-a-water-network) · [23 A few load tests](#23-a-few-load-tests) ·
[24 Is the mesh fine enough?](#24-is-the-mesh-fine-enough)

**E. Reference**: [25 Which check do I need?](#25-which-check-do-i-need) · [26 Limits](#26-limits) ·
[27 Common questions](#27-common-questions) · [28 Words](#28-words)

---

# A. The idea

## 1 Englib in one minute

![What Englib does: you calculate, you say what must hold, Englib checks every case](civil-guide/minute.svg)

Your way of working does not change. You add one sentence to a calculation: *what must be true, and for which
range*. Englib is free, runs on your computer, and sends nothing outside.

## 2 A first proof

A floor beam carries 20 to 25 kN/m. Its span is 5.8 to 6.2 m, because the drawings are not final. Is the stress always
below 235 MPa? You could calculate nine cases, the nine dots. Englib proves the whole blue area:

![A few cases, or every load and span in the ranges](civil-guide/points-or-all.svg)

In Python, you write your formula as always, and the claim above it:

```python
import englib

W = 557e-6      # section modulus of the beam (IPE 300), in m³

@englib.proved(w=(20e3, 25e3), L=(5.8, 6.2),
               ensures=lambda s: s <= 235e6)
def stress(w, L):
    """The largest bending stress, in Pa (N and m)."""
    return w * L**2 / 8 / W

print(round(stress(22e3, 6.0) / 1e6), "MPa")
```

```text
178 MPa
```

The claim is true, so nothing else happens: you get your number, as before. For one beam you know which case is the
worst. For a formula with ten inputs, or a frame with twenty load cases, you may not.

**To try it**, install it once (Python 3.10 or later; this guide was tested with release 0.9.9):

```bash
pip install "englib-cert[numpy,check]"
```

## 3 When the claim is false

The beam is strong enough. Does it sag by more than its span divided by 250?

```python
I = 8356e-8     # second moment of area, in m⁴

def sag(w, L):
    """Deflection divided by the span."""
    return 5 * w * L**3 / (384 * 210e9 * I)

try:
    englib.prove(sag, lambda r: r <= 1/250,
                 w=(20e3, 25e3), L=(5.8, 6.2))
except englib.Disproved as e:
    print(e.counterexample)
    print(str(e).split(". ")[1])
```

```text
{'w': 25000.0, 'L': 6.2}
A fix that passes the check: keep w at 22610 or less (now up to 25000).
```

You get a case that fails, and a change that passes. This second line is often the most useful one: it is the limit that
you were looking for. It is on the safe side: the exact limit can be a little further.

![The claim on the deflection is false in one corner of the ranges](civil-guide/too-much-sag.svg)

| Answer | Meaning |
|---|---|
| nothing happens | the claim is **proved** |
| `Disproved` | the claim is **false**, and you see where |
| `NotProven` | Englib found **no proof**. The claim may be true or false |

The last two stop your program, so that you cannot miss them.

## 4 What is proved, and what stays your task

![What is proved, and what stays the engineer's task](civil-guide/claims.svg)

Englib proves that the **calculation** is right for the whole range. It cannot know whether the **model** fits: the
loads, the supports, the soil. And it never says that a real structure is safe. That needs a design code, inspections,
and you.

## 5 Why you can trust the answer

![From your calculation to a proved answer](civil-guide/pipeline.svg)

Englib does not trust your program, and not its own search either. The result goes into a small file, the
**certificate**. A separate program, the **checker**, calculates it again with exact fractions. The rules of the checker
are proved in [Lean](https://lean-lang.org), a program that verifies mathematical proofs. So a mistake in your program
can cause a refusal. It cannot cause a false "proved".

---

# B. Energy works

![Four energy works, and the section that checks each](civil-guide/energy.svg)

Each section has the same three parts: the question, the answer, and **what you do with it**.

## 6 A dam: how far may the uplift rise?

**Question.** Water pushes a concrete dam, and friction on the ground holds it. Water also gets under the dam and lifts
it a little: the *uplift*. Drains keep it low. Is the safety against sliding at least 1.2 for every water level from 40
to 48 m? And what if the drains clog?

![Forces on a gravity dam, and how far the uplift may rise](civil-guide/dam.svg)

```python
def sliding(level, uplift):
    """Friction divided by push, for one metre of dam (kN, m)."""
    weight = 24 * 50 * 42 / 2                  # 50 m high, 42 m at the base
    push = 9.81 * level**2 / 2
    lift = uplift * 9.81 * level * 42 / 2      # 1: no drain works
    return 0.8 * (weight - lift) / push

dam = englib.proved(level=(40, 48), uplift=(0.2, 0.6),
                    ensures=lambda s: s >= 1.2)(sliding)
print("today:", round(dam(46, 0.35), 2))

try:
    englib.prove(sliding, lambda s: s >= 1.2, level=(40, 48), uplift=(0.2, 1))
except englib.Disproved as e:
    print(e.counterexample)
    print(str(e).split(". ")[1])
```

```text
today: 1.69
{'level': 48.0, 'uplift': 1.0}
A fix that passes the check: keep uplift at 0.831 or less (now up to 1).
```

**Answer.** Proved for every level, as long as the uplift stays between 0.2 and 0.6 of its greatest value. With clogged
drains the claim is false. The limit is **0.83**.

**What you do with it.** Now you know what to watch, and the limit for the alarm, which you set below it. Give each
new measurement to the same function. It stops when the value leaves the range of the proof:

```python
for measured in (0.41, 0.55, 0.68):
    try:
        print(measured, "-> safety", round(dam(46, measured), 2))
    except englib.OutsideProof as e:
        print(measured, "->", str(e).split(":")[0])
```

```text
0.41 -> safety 1.64
0.55 -> safety 1.54
0.68 -> uplift = 0.68 is outside the proved range, 0.2 to 0.6
```

**Not covered.** Earthquake, ice, silt, cracks at the base, and the strength of the rock. Friction is an input.

## 7 An offshore wind turbine: does it swing with the rotor?

**Question.** The rotor makes 6 to 9.6 turns per minute: 0.10 to 0.16 per second. Each blade passes the tower too, so
there is a second beat, three times faster. If the tower swings at one of these beats, the movements grow and the steel
tires. The tower must stay between them, with 10 % to spare: from 0.176 to 0.27 Hz. Its free length is not known
exactly, because of the soil. And the sea may dig a hole round the foot, which makes it longer.

![Keep the natural frequency between the two beats of the rotor](civil-guide/offshore.svg)

```python
def frequency(length, top_mass):
    """Swings per second of the tower on its pile (m, kg)."""
    stiffness = 3 * 210e9 * 9.4 / length**3        # second moment 9.4 m⁴
    mass = top_mass + 0.24 * 12_100 * length       # 12.1 t for each metre
    return (stiffness / mass)**0.5 / (2 * 3.14159265)

between = lambda f: (f >= 0.176) & (f <= 0.27)
tower = englib.prove(frequency, between,
                     length=(130, 145), top_mass=(600e3, 700e3))
print("proved:", tower.ok)

try:                                               # the sea digs
    englib.prove(frequency, between,
                 length=(130, 165), top_mass=(600e3, 700e3))
except englib.Disproved as e:
    print(str(e).split(". ")[1])
```

```text
proved: True
A fix that passes the check: keep length at 160.62 or less (now up to 165).
```

**Answer.** Proved for every length from 130 to 145 m and every mass of the turbine from 600 to 700 t. If the sea digs,
the limit is a free length of **160.6 m**.

**What you do with it.** Before each survey of the sea bed you know which depth is a problem. When the supplier changes
the turbine, change two numbers and run it again.

**Not covered.** This is a formula for a first design: one equal tube, held at one point in the ground. For the final
design, take the matrices of your finite element program, as in section 9.

## 8 A nuclear containment: how much force may the tendons lose?

**Question.** Steel tendons run round the containment wall and press the concrete together. In an accident, the pressure
inside pulls it apart. The concrete must stay pressed by at least 1 MPa. But tendons lose force over the years.

![Tendons press the concrete together; the pressure pulls it apart](civil-guide/containment.svg)

```python
def pressed(loss, thickness):
    """What stays of the compression round the wall, in MPa."""
    tendons = 16 * (1 - loss)          # MN for each metre of height
    pressure = 0.5 * 22                # 0.5 MPa inside, radius 22 m
    return (tendons - pressure) / thickness

wall = englib.prove(pressed, lambda c: c >= 1,
                    loss=(0.05, 0.20), thickness=(1.15, 1.25))
print("proved:", wall.ok)
try:
    englib.prove(pressed, lambda c: c >= 1,
                 loss=(0.05, 0.30), thickness=(1.15, 1.25))
except englib.Disproved as e:
    print(str(e).split(". ")[1])
```

```text
proved: True
A fix that passes the check: keep loss at 0.2335 or less (now up to 0.3).
```

**Answer.** Proved up to a loss of 20 %, for every thickness within the tolerance of the building. The limit is **23 %**.

**What you do with it.** At each inspection, compare the measured loss with the 20 % of the proof and the 23 % of the
limit. If the trend goes there, you know it years before.

**Not covered.** The dome, the openings, the base of the wall, heat, and the steel liner. They need a finite element
model: section 13 checks its stresses.

## 9 A power plant: does the turbine shake its foundation?

**Question.** A steam turbine stands on a concrete table and turns at 3000 rpm, 50 times per second. No natural
frequency of the table may be near, here from 45 to 55 Hz. Is it still true for a machine at 1500 rpm, the usual speed
in many nuclear plants?

![A turbine on its concrete table, and its frequencies](civil-guide/turbine-table.svg)

`K` and `M` are the stiffness and the mass from your finite element program (here very small, in N/m and kg):

```python
import numpy as np

K = 1e9 * np.array([[6, -3, 0], [-3, 5, -2], [0, -2, 2]])
M = np.diag([400e3, 300e3, 250e3])

fast = englib.frequencies(K, M, avoid=[(45, 55)])
print(fast.summary.split("; counted")[0])
try:
    englib.frequencies(K, M, avoid=[(22.5, 27.5)])       # 1500 rpm
except englib.NotProven as e:
    print(str(e).split(": ")[-1])
```

```text
frequency 1 in [7.122814, 7.122829) Hz; frequency 2 in [17.000896, 17.000931) Hz; frequency 3 in [25.787621, 25.787674) Hz
some natural frequency may lie in the band [22.500000, 27.500000] Hz
```

**Answer.** Each natural frequency is caught between two close numbers, and they are *counted*: none is missing. A
program that searches for frequencies can overlook one. At 3000 rpm the table is fine. At 1500 rpm it is not.

**What you do with it.** Run it each time the table or the machine changes. The same line works for a pump, a fan or a
footbridge.

**Not covered.** How strongly it shakes, and the soil if it is not in `K`. A model with three masses has three frequencies;
a real table needs a finer one.

## 10 A heavy lift

**Question.** A crane lifts a nacelle of 280 t. Is it within the load chart of the crane, at the place where it will
really stand?

![Two places for the crane: one lift is allowed, the other is not](civil-guide/lift.svg)

```python
from englib_cert import lifts_certificate

chart = {"crawler crane": [(20, 420), (30, 300), (40, 210), (50, 150)]}

def lift(distance):
    """Distance in m from the crane to the hook; loads in t."""
    return englib.require(lifts_certificate(chart, [
        dict(name="nacelle", crane="crawler crane", radius=distance, load=280),
        dict(name="blade", crane="crawler crane", radius=45, load=60)]))

print("proved:", lift(28).ok)
try:
    lift(34)
except englib.NotProven as e:
    print(e)
```

```text
proved: True
lifts: "nacelle": 280 t at 34 m is more than the 210 t "crawler crane" may lift there, read at 40 m (33.4% too high). Fix: bring it within 30 m of the crane
```

**Answer.** At 28 m the lift is allowed. At 34 m it is not, and you see why and how to correct it.

**What you do with it.** Put all lifts of a site in one list. When a crane moves, run the list again.

**Not covered.** The wind, the ground under the crane, and whether the chart is the one for this set-up of the crane.

## 11 More checks for energy works

Each name leads to a page with the exact claim, its limits and the data to give.

| Work | Question | Check |
|---|---|---|
| **Dams and hydro** | water that seeps through the ground, from a network model | [`potential-network`](kinds/potential-network.md) |
| | the power of a small plant at a given flow | [`hydro-power`](kinds/hydro-power.md) |
| | the head that a penstock loses | [`pipe-loss`](kinds/pipe-loss.md) |
| **Offshore wind** | the damage of years of waves and wind, from a load record | [`fatigue-history`](kinds/fatigue-history.md) |
| | a tower or a chimney that swings in a steady wind | [`vortex-shedding`](kinds/vortex-shedding.md) |
| | a few load tests on piles, and a model | section [23](#23-a-few-load-tests) |
| **Nuclear** | the pressure in a containment after steam is released | [`containment`](kinds/containment.md) |
| | the peaks of an earthquake analysis, mode by mode | [`modal-combination`](kinds/modal-combination.md) |
| | how long to wait before waste is below a limit | [`radioactive-decay`](kinds/radioactive-decay.md) |
| **Plants** | pressure and heat that come and go for years | [`shakedown`](kinds/shakedown.md) |
| | parts of a building model in the same place | [`clash`](kinds/clash.md) |
| | a building that loses one column | [`frame-removal`](kinds/frame-removal.md) |

**In the next release** (already on [GitHub](https://github.com/englib-community/Englib)): how wrong a computed temperature
in a concrete block can be while it cools, [`tet-heat-error`](kinds/tet-heat-error.md); the collapse load of soil and
other plane bodies, [`plane-collapse`](kinds/plane-collapse.md); how often a safety system with several channels is
down, [`demand-failure-probability`](kinds/demand-failure-probability.md).

---

# C. Every day

## 12 When it helps

![When Englib helps, from the first sketch to the years of service](civil-guide/project.svg)

Start with **one** calculation that you repeat often, and one limit that matters. This takes a few minutes: copy the
formula, write the ranges, write the limit.

**You work with a spreadsheet?** It stays as it is. Copy the formula and the ranges from it, as in section 2.
**MATLAB or Octave?** A claim beside a formula works there [without Python](matlab.md).
**A finite element program?** See the next section.

## 13 Results of a finite element program

**Question 1.** The program solved `K u = f`. Are the movements `u` right, and below the limit? Here the wind pushes an
office building with three floors. The top may move by 18 mm:

![How far each floor moves in the wind](civil-guide/sway.svg)

```python
K = 1e6 * np.array([[60, -30, 0], [-30, 55, -25], [0, -25, 25]])
wind = np.array([30e3, 45e3, 60e3])
u = np.linalg.solve(K, wind)                  # or from your program

englib.solve(K, wind, u, limit=9 / 500)       # silent: proved
try:
    englib.solve(K, wind, u, limit=0.010)
except englib.NotProven as e:
    print(e)
```

```text
K u = f (3 unknowns) within limits: entry 3: |v| plus the error bound is 0.010400; the limit is 0.010000
```

Englib does not solve the system again. It proves how far `u` can be from the exact solution, and adds this before it
compares. `K` may be large and sparse: see [`sparse-system`](kinds/sparse-system.md).

**Question 2.** The program gives stresses for each load case. Do they stay within the strength of the concrete at every
point, for **every** mix of the loads? Here are three points of a dam, in MPa: its own weight, a reservoir from empty to
full, and the seasons, from a warm summer (−1) to a cold winter (1):

```python
from englib_cert import stress_field_certificate

#          across, up, shear: one line for each point
weight = [[0.0, -1.2, 0.0], [0.0, -0.9, 0.1], [-0.1, -0.5, 0.0]]
water = [[0.0, 0.7, 0.3], [0.0, -1.5, 0.5], [0.0, -0.3, 0.1]]
season = [[0.1, 0.4, 0.0], [0.1, 0.3, 0.0], [0.2, 0.3, 0.1]]

def dam_stress(coldest):
    return englib.require(stress_field_certificate(
        "principal", {"own weight": weight, "water": (water, (0, 1)),
                      "season": (season, (-1, coldest))},
        tension="0.35", compression=10, unit="MPa",
        components=["xx", "yy", "xy"], ids=[101, 102, 103]))

print("proved:", dam_stress(1).ok)
try:
    dam_stress(1.5)                           # a much colder winter
except englib.NotProven as e:
    print(str(e).split(". Fix")[0])
```

```text
proved: True
stress-field: greatest principal stress 0.42604 MPa (limit 0.35 MPa): 1.217257 times the limit at the worst of 1 points above it (of 3): point 0 (id 101) with the factors own weight 1, water 1, season 1.5
```

The refusal names the point of your model and the mix of loads that is the worst there. A model with many thousands of
points works in the same way: see [`stress-field`](kinds/stress-field.md).

**Not covered.** That the mesh is fine enough (section [24](#24-is-the-mesh-fine-enough)) and that the model describes the
structure.

## 14 Loads that act together

**Question.** The roof carries its own weight, people, wind and snow. Each load has a factor, and each factor may be
large or small. Which combination is the worst, and does the structure still hold?

With four loads there are already 16 corners. For each part of the structure, another one may be the worst: wind can
even help in one place and harm in another.

We look at two places of a frame. For each load, a frame program gave the bending moment there, in kNm:

| Place | own weight | people | wind | snow |
|---|---|---|---|---|
| corner of the frame | 60 | 45 | 20 | 15 |
| foot of the column | −35 | −30 | 55 | −10 |

The wind may blow from both sides, so its factor goes from −1.5 to 1.5:

```python
from fractions import Fraction as F
from englib_cert import combinations_certificate

moments = [[60, 45, 20, 15],
           [-35, -30, 55, -10]]
smallest = [1, 0, F(-3, 2), 0]                  # factor of each load
largest = [F("1.35"), F("1.5"), F("1.5"), F("1.5")]

def hold(corner, foot):
    """Do the two places hold, with these strengths in kNm?"""
    return englib.require(combinations_certificate(
        effects=moments, low=smallest, high=largest,
        capacity=[corner, foot]))

print("proved:", hold(210, 190).ok)
try:
    hold(210, 170)
except englib.NotProven as e:
    print(e)
```

```text
proved: True
combinations: point 2: the worst combination gives 189.750; the capacity is 170.000
```

**Read the answer.** With 190 kNm at the foot of the column, **every** combination of the factors holds, not only the
corners. With 170 kNm it does not, and you see what the worst combination needs: 189.75 kNm. ("Point 2" is the second
place, the foot of the column.) This is how the worst combination there is made:

![Each load adds its worst part to the moment at the foot of the column](civil-guide/combinations.svg)

**Not covered.** The factors are your input. Which factors a design code asks for is your decision.

`F("1.35")` is the exact fraction 135/100.

## 15 The record

At the end of a calculation, print what was proved and what was **taken for granted**:

```python
report = englib.report()
print(len(report.proved), "proved,", len(report.failed), "not proved")
for line in report.assumed[:3]:
    print("-", line)
```

```text
9 proved, 9 not proved
- the calculation in exact arithmetic: the rounding of the program that computes the formula is not covered
- the formula is the right model
- the input ranges cover the real values
```

(The claims that are not proved are the ones that this guide made false on purpose.) Read the assumptions with a
colleague. They are the questions that no program can answer for you.

`result.save("lift.json")` writes the certificate. Put it beside the calculation note: the client, the reviewer or the
authority can check it again in seconds with `englib-check lift.json`, without your program and without trusting it.

## 16 Design codes

**Englib does not replace Eurocode, ACI or any other design code.** A proof says that a calculation is right. A design
code says which calculation you must do, and with which factors.

Two things are possible:

- **use the numbers of your code as inputs**, as in this guide: factors, limits, strengths;
- **write a rule of the code as a check**, with [`design-code`](kinds/design-code.md). You give the standard, its
  edition and the clause. The check then holds for every input in the ranges. *The copy of the rule must be reviewed
  by a qualified person.* The checker cannot know if you copied it correctly.

---

# D. Look it up

The parts of a small hall. Each section stands alone: read only the one that you need.

![The hall, and the section that checks each part](civil-guide/hall.svg)

## 17 A column

A thin column under a load can bend out suddenly. This is *buckling*. Is our load far enough from it?

![A column buckles when its load reaches the Euler load](civil-guide/buckling.svg)

For a straight column with a hinge at both ends, buckling starts at the **Euler load** `π² E I / h²`. Our column is
an HEB 200, 3.0 to 3.5 m high, and carries 1.0 to 1.2 MN. We want the Euler load to be at least 2.5 times the load:

```python
@englib.proved(P=(1.0e6, 1.2e6), h=(3.0, 3.5),
               ensures=lambda n: n >= 2.5)
def buckling_margin(P, h):
    """Euler load divided by the load (weak axis)."""
    return 3.14159**2 * 210e9 * 2003e-8 / h**2 / P

print(round(buckling_margin(1.1e6, 3.2), 2))
print(buckling_margin.proof.ok)
```

```text
3.69
True
```

In the drawing, the blue bar is our range of loads and heights. All of it stays below the dashed line.

**Not covered.** A real column is never perfectly straight, and its steel can yield before it buckles. This is why a
design code reduces the strength further. The Euler load alone is not a design.

For a whole structure, your program gives the stiffness matrix `K` and the geometric matrix `KG`. Then
`englib.buckling(K, KG, factor=2.5)` proves that nothing buckles up to 2.5 times the loads.

## 18 A truss

Does the truss hold its shape at all? Four bars with pins at the corners fold like a cardboard box. A
fifth bar makes them stiff:

![Four bars fold, one more bar makes them stiff](civil-guide/mechanism.svg)

```python
from englib_cert import TrussProblem, stability_certificate

def square(bars):
    return stability_certificate(TrussProblem(
        coords=[(0, 0), (3, 0), (3, 3), (0, 3)],
        elements=bars,
        loads=[(0, 0)] * 4,
        supports=[(0, [True, True]), (1, [False, True])]))

sides = [(0, 1), (1, 2), (2, 3), (3, 0)]
print(englib.require(square(sides + [(0, 2)])).summary)
try:
    englib.require(square(sides))
except englib.NotProven as e:
    print(str(e).split("'mechanism': ")[1].split(" (if")[0])
```

```text
determinate: carries every load; nodes = 4, dim = 2, elements = 5
mechanism: some load cannot be carried; nodes = 4, dim = 2, elements = 4
```

**Read the answer.** A truss that moves without any change of length of its bars is a **mechanism**. For this answer
too, there is a proof: the checker verified the movement itself.

Is each bar strong enough? This is the roof truss, 8 m long and 1 m high, with 50 kN at each upper
joint:

![Forces in the roof truss: pushed members may buckle](civil-guide/truss.svg)

A pulled bar must not be stretched too much. A pushed bar must also not buckle. We give each bar its area, its
stiffness and its strength (N and m), and name the rule for buckling:

```python
from englib_cert import (EULER_V1, Buckling, Member,
                         design_certificate, warren_truss)

def tube(area, second_moment):
    """A round steel tube; the stress may reach 235 / 1.1 MPa."""
    return Member(area=F(area), second_moment=F(second_moment),
                  allowable_stress=F(235_000_000) / F("1.1"),
                  yield_stress=F(235_000_000),
                  young_modulus=F(210_000_000_000))

roof = warren_truss(4, load=-50_000)
chord = tube("1318e-6", "1.160e-6")          # 88.9 mm x 5 mm
diagonal = tube("707e-6", "0.282e-6")        # 60.3 mm x 4 mm
bars = [chord if roof.coords[u][1] == roof.coords[v][1] else diagonal
        for u, v in roof.elements]

def roof_holds(safety):
    # 9.8696 is a little less than π²: on the safe side
    rule = Buckling(EULER_V1, F(safety), F(1), F("9.8696"))
    return englib.require(design_certificate(roof, bars, rule))

print("proved:", roof_holds(2).ok)
try:
    roof_holds(3)
except englib.NotProven as e:
    print(e)
```

```text
proved: True
truss-design: members[7]: buckling check fails (law euler version 1: above its capacity or outside its range)
```

**Read the answer.** With a safety factor of 2 against buckling, all 15 bars are fine: the forces are in balance at
each joint, no bar is stressed too much, and no pushed bar buckles. With a factor of 3, bar 7 fails (the
program counts the bars from 0). It is the first diagonal at the left, which is pushed with 141 kN.

**Not covered.** The joints, the welds and the bending of the bars. The model has perfect pins.

## 19 A frame: how much can it carry?

Steel can bend a lot before it breaks. So a frame does not fall when *one* point reaches its limit. How
many times can the loads grow until it really falls?

When a point of a member reaches its full strength in bending, it turns like a rusty hinge. This is a **plastic
hinge**. The frame falls when there are enough hinges for a part of it to move:

![The collapse load is caught between two numbers](civil-guide/collapse.svg)

Two old theorems catch the answer from both sides:

- find forces that are **in balance** and nowhere above the strength: the frame carries *at least* this load;
- find a **movement** with hinges: the frame carries *at most* this load.

`frame_collapse` searches for both (it needs numpy and scipy). The checker verifies both. Here in kN and m:

```python
from englib_cert import (PlasticMember, frame_collapse,
                         frame_collapse_certificate)

joints = [(0, 0), (0, 4), (3, 4), (6, 4), (6, 0)]
column = dict(axial=1200, shear=400, bending=100)     # strengths
beam = dict(axial=1500, shear=500, bending=150)
frame = [PlasticMember(0, 1, **column), PlasticMember(1, 2, **beam),
         PlasticMember(2, 3, **beam), PlasticMember(4, 3, **column)]
loads = {1: (20, 0, 0), 2: (0, -80, 0)}               # wind, floor
fixed = {0: (True, True, True), 4: (True, True, True)}

result = englib.require(frame_collapse_certificate(
    joints, frame, loads, fixed, required=1.5))
print(result.summary)
```

```text
collapse factor between 1.9946 and 1.9947, 4 members
```

**Read the answer.** The frame carries 1.5 times the loads. In fact it falls at 1.99 times the loads, not before and not
later: the two sides meet.

**Not covered.** The members must be able to bend enough without breaking or buckling, and the movements must stay
small. This is a question about sections and joints, and the design code has rules for it.

## 20 Reinforced concrete

How large a moment does a concrete section carry? And does it warn before it fails?

Concrete is strong when it is pushed, and weak when it is pulled. So steel bars take the pull:

![Forces in a reinforced concrete section in bending](civil-guide/concrete.svg)

If the steel yields first, the beam bends and cracks long before it fails. People see it. If the concrete is crushed
first, there is no warning. So the check asks for both: enough strength, **and** steel that yields first. Here in N and mm:

```python
from englib_cert import concrete_section_certificate

def section(steel, moment):
    """300 mm wide, bars 450 mm deep; steel in mm², moment in kNm."""
    return englib.require(concrete_section_certificate(
        width=300, depth=450, steel=steel, yield_stress=435,
        modulus=200_000, stress=20, ratio=F("0.8"),
        strain=F("0.0035"), moment=moment * 10**6))

print(section(1200, 200).summary)
for steel, moment in ((1200, 220), (4500, 200)):
    try:
        section(steel, moment)
    except englib.NotProven as e:
        print(e)
```

```text
moment 200000000 carried, steel yields first
concrete-section: the section carries 212193000, less than the moment 220000000
concrete-section: the concrete fails before the steel yields
```

**Read the answer.** The section carries 200 kNm, but not 220 (the program answers in N·mm). The last line may be a surprise: with almost four times more
steel, the section is refused, because now the concrete fails first. *More steel is not always better.*

**Not covered.** Shear, cracks, deflection, and how the bars are held in the concrete. The numbers of the concrete block
(`stress`, `ratio`, `strain`) are your input: take them from your design code.

For columns, with a moment and a push together, see [`rc-interaction`](kinds/rc-interaction.md).

## 21 Footing and retaining wall

Can the ground carry the column? The load does not stand exactly in the middle, so it presses more on
one side:

![A load with a moment presses more on one side of the footing](civil-guide/footing.svg)

```python
from englib_cert import footing_certificate

soil = [(2, 20_000), (3, 40_000)]    # thickness (m), stiffness (kPa)

def footing(load):
    """2 m x 2 m, in kN and m: at most 250 kPa and 5 cm."""
    return englib.require(footing_certificate(
        soil, width=2, length=2, load=load, moment=100,
        pressure=250, settlement=F("0.05")))

print(footing(600).summary.split(". ")[0])
try:
    footing(900)
except englib.NotProven as e:
    print(e)
```

```text
2 layers; pressure 225, limit 250 (10% to spare)
footing: the pressure 300 is above the allowed one 250 (20% too high). Fix (one input changed, the others as they are): width at least 2.32 (+16%) or length at least 2.4 (+20%).
```

**Read the answer.** For 900 kN the pressure is too high, and you get two ways to correct it.

**The retaining wall** beside the hall holds back 3 m of soil. Two things can go wrong:

![The soil pushes the wall, the weight holds it](civil-guide/wall.svg)

```python
from englib_cert import retaining_wall_certificate

def wall(weight):
    """3 m of dry soil, in kN and m, for one metre of wall."""
    return englib.require(retaining_wall_certificate(
        k=F(1, 3), soil=18, height=3, weight=weight, arm=1,
        friction=F(1, 2), factor=F("1.5")))

print("proved:", wall(120).ok)
try:
    wall(70)
except englib.NotProven as e:
    print(e)
```

```text
proved: True
retaining-wall: sliding: the soil pushes 40.5 kN (with the factor), the base holds only 35.0 kN
```

**Read the answer.** The soil pushes with 27 kN. With the safety factor of 1.5 this gives 40.5 kN. A wall of 120 kN
neither slides nor tips over. A wall of 70 kN slides.

**Not covered.** Water behind the wall, which can push much more than dry soil. Drain it, or calculate it.

## 22 A water network

A tank feeds a network of pipes with two loops. Do the calculated flows really fit?

![A water network with two loops: flows in litres per second](civil-guide/water.svg)

Two rules must hold. At each point, the water that comes in goes out. Along each pipe, the head falls by `r Q²`, where
`r` is the resistance of the pipe. Here in m and m³/s:

```python
from englib_cert import PipeNetwork, pipe_network_certificate

pipes = [(0, 1, 400), (1, 2, 2600), (2, 3, 2600), (1, 4, 2600),
         (4, 3, 2600), (4, 5, 5200), (3, 6, 5200), (5, 6, 5200)]
demand = [0, 5, 10, 10, 10, 8, 7]             # litres per second
network = PipeNetwork(7, [(u, v, F(r)) for u, v, r in pipes],
                      {0: F(60)}, [F(q, 1000) for q in demand])

state = pipe_network_certificate(network)     # solves the network
print(englib.require(state).ok)
print("lowest head:", round(min(float(F(h)) for h in state["heads"]), 1), "m")
```

```text
True
lowest head: 57.2 m
```

**Read the answer.** The balance of water is exact. The head is right within a tiny tolerance that is written in the certificate.

**Not covered.** The resistance of old pipes: measure it, or use a range.

## 23 A few load tests

I have a model for the settlement of a footing, and money for three load tests. What can I claim about
**all** loads between 100 and 600 kN?

With so few tests, statistics say almost nothing. But you know some physics: the error of the model does not jump. Say
how fast it can change with the load. Here we assume at most 0.01 mm for each kN. Then each test also speaks for
the loads around it:

![What three load tests say about the error of a settlement model](civil-guide/load-tests.svg)

```python
loads = dict(load=(100, 600))
known = dict(slopes={"load": 0.01}, uncertainty=0.5, max_error=3)
tests = [dict(load=200, measured=5.1, predicted=4.4)]
try:
    englib.few_tests(tests, **known, **loads)
except englib.NotProven as e:
    print("make the next test at", e.next_test)

tests += [dict(load=600, measured=16.4, predicted=15.0),
          dict(load=400, measured=10.6, predicted=9.6)]
print("proved:", englib.few_tests(tests, **known, **loads).ok)
```

```text
make the next test at {'load': 600.0}
proved: True
```

**Read the answer.** After three tests, the model is wrong by at most 3 mm at every load of the range. When the tests are
not enough, Englib says which next test helps most.

**You must justify the slope.** It is an assumption about the real soil. The tests can contradict it, and then the
check refuses. They cannot prove it. The page [`few-tests-validation`](kinds/few-tests-validation.md) says where such a
number can come from, and how the number of tests grows with the number of inputs.

**Many inputs, and few tests?** [Verification and validation](research-vv.md) shows how to choose the tests, and how to
compare one simulation with one experiment.

## 24 Is the mesh fine enough?

A finite element result changes when you refine the mesh. How far is it still from the exact value?

![Three meshes show how far the result still is from the exact one](civil-guide/meshes.svg)

Calculate the same thing on three meshes, each twice as fine as the one before. Give the results with the finest first:

```python
from englib_cert import grid_convergence_certificate

study = englib.require(grid_convergence_certificate(
    solutions=["17.52", "17.38", "16.86"],
    refinement_ratio=2, formal_order=2))
print(study.summary)
```

```text
three meshes: observed order ≈ 1.893: observed and formal orders agree within 10%, p = p_f, factor of safety 1.25, Richardson estimate 17.566666; U = 0.058333
```

**Read the answer.** The error falls with the *order* 1.89, close to the 2 that the theory gives for these elements. This is a
good sign. The estimate of the exact value is 17.57, with an uncertainty `U` of 0.06.

**This is an estimate, not a proved limit.** The checker proves that the calculation follows the published rule. For some
elements there are **proved** limits of the error: [`elastic-tri-error`](kinds/elastic-tri-error.md) (plane parts) and
[`elastic-brick-error`](kinds/elastic-brick-error.md) (solids).

---

# E. Reference

## 25 Which check do I need?

![Your question, the check, and the section that explains it](civil-guide/chooser.svg)

If your problem is not there, look at [examples by problem](examples-by-problem.md). If you have a formula, you can
always start with `englib.proved`.

More checks for civil works:

| Topic | Checks |
|---|---|
| Beams and floors | [`beam`](kinds/beam.md), [`joists`](kinds/joists.md), [`polygon-section`](kinds/polygon-section.md) (area and stiffness of any section) |
| Frames | [`frame`](kinds/frame.md), [`space-frame`](kinds/space-frame.md), [`frame-removal`](kinds/frame-removal.md) (one column is lost), [`plastic-collapse`](kinds/plastic-collapse.md) |
| Earthquakes | [`storeys`](kinds/storeys.md), [`frame-ductile`](kinds/frame-ductile.md), [`frame-capacity-design`](kinds/frame-capacity-design.md), [`modal-combination`](kinds/modal-combination.md) |
| Cables and slopes | [`cable`](kinds/cable.md), [`dry-slope`](kinds/dry-slope.md) |
| On the site | [`lifts`](kinds/lifts.md) (crane loads), [`clash`](kinds/clash.md) (parts of a building model in the same place), [`crew-duration`](kinds/crew-duration.md) |
| People | [`evacuation`](kinds/evacuation.md), [`egress-width`](kinds/egress-width.md) |
| Surveying | [`levelling-loop`](kinds/levelling-loop.md), [`helmert-fit`](kinds/helmert-fit.md), [`trilateration`](kinds/trilateration.md) |

## 26 Limits

- **The model is yours.** Loads, supports, connections and material laws are inputs. A proof about a wrong model is a
  proof about nothing useful.
- **Formulas.** `englib.proved` knows `+ - * / **`, roots, `exp`, `log` and the functions of angles. With many inputs
  and wide ranges, a proof takes longer, and it may not be found.
- **Steel, concrete, soil.** Linear behaviour, plastic hinges and simple soil models are covered. Cracks, creep,
  large movements, contact and damage over time are mostly not.
- **Finite elements.** Any solution of `K u = f` can be checked. Proved limits of the error of the *mesh* exist only for some elements.
- **Codes.** No design code is built in and approved.

> A proved certificate means that the stated model and numbers meet the claim. It never means that a real structure is
> safe. See the [disclaimer](../DISCLAIMER.md).

## 27 Common questions

**Is it slow?** The examples of this guide take between a hundredth of a second and a few seconds. A claim beside a
function is proved once. After that, each call only compares the inputs with the ranges.

**Why "exact fractions"?** A computer stores 0.1 only approximately. Englib reads 0.1 as 1/10. So there is no rounding in
the check, and nothing to discuss about tolerances.

**The answer is `NotProven`, but I am sure that the claim is true. What now?** Make the ranges smaller, or cut them into
parts. Write the formula so that each input appears only once, if you can. Or claim a little less.

**Can I use it for a real project?** You can use it to check your calculations. The responsibility stays with the
engineer who signs, as with any other program.

**Do my data leave my computer?** No. The checker runs on your machine and needs no network.

**What does it cost?** Nothing. Englib is free and open source (Apache 2.0).

**I found an error, or a check is missing.** Please [tell us](https://github.com/englib-community/Englib/issues). An engineer who
says "this model is misleading" helps as much as one who writes code.

## 28 Words

| Word | Meaning here |
|---|---|
| **claim** | a sentence that is true or false, such as "the stress is at most 235 MPa for all loads from 20 to 25 kN/m" |
| **range** | the smallest and the largest value that an input can have |
| **proved** | true for every value in the ranges, by a mathematical proof |
| **certificate** | a file with a claim and the numbers that show why it is true |
| **checker** | the program `englib-check`, which verifies certificates |
| **counterexample** | values for which a claim is false |
| **model** | the simplified picture of the structure that you calculate with |
| **mechanism** | a structure, or a part of it, that can move without resistance |
| **plastic hinge** | a point where a member bends at its full strength |
| **natural frequency** | how many times per second a structure swings when you push it once and let go |
| **mesh** | the small parts into which a finite element program cuts a structure |
| **Lean** | the program that verified the proofs behind the checker |

More to read: [daily usage](daily-usage.md) (one line for each result of numpy and scipy),
[verification and validation for research](research-vv.md), and [the list of all checks](certificate-kinds.md).
