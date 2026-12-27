# Englib for civil engineers and researchers

You calculate a beam, a frame, a footing. You get numbers from a spreadsheet, a Python script or a finite element
program. This guide shows how to go one step further: to have the result **proved**, for every load and every span
in the ranges that you choose.

You need to know the basics of structures and a little Python. You do not need to know Lean, or any logic.

**Three ways to read it**

| You have | Read |
|---|---|
| 10 minutes | sections [1](#1-the-problem) to [5](#5-when-the-claim-is-false) |
| an hour, as an engineer | also part B, then [21](#21-in-the-daily-work-of-an-office) to [24](#24-limits) |
| an hour, as a researcher | also sections [13](#13-is-the-answer-of-my-program-right) to [20](#20-results-that-others-can-check) |

## Contents

**A. Start here**: [1 The problem](#1-the-problem) · [2 What is proved, and what is not](#2-what-is-proved-and-what-is-not) ·
[3 Install](#3-install) · [4 The floor beam: a first proof](#4-the-floor-beam-a-first-proof) ·
[5 When the claim is false](#5-when-the-claim-is-false) · [6 How it works](#6-how-it-works)

**B. A small hall, part by part**: [7 Loads that act together](#7-loads-that-act-together) ·
[8 The column: does it buckle?](#8-the-column-does-it-buckle) · [9 The roof truss](#9-the-roof-truss) ·
[10 The whole frame: how much can it carry?](#10-the-whole-frame-how-much-can-it-carry) ·
[11 Reinforced concrete](#11-reinforced-concrete) · [12 Footing and retaining wall](#12-footing-and-retaining-wall)

**C. Results of your programs**: [13 Is the answer of my program right?](#13-is-the-answer-of-my-program-right) ·
[14 Will it shake?](#14-will-it-shake) · [15 A water network](#15-a-water-network) ·
[16 More checks](#16-more-checks)

**D. For researchers**: [17 A model and a few real tests](#17-a-model-and-a-few-real-tests) ·
[18 Is the mesh fine enough?](#18-is-the-mesh-fine-enough) ·
[19 One simulation, one experiment](#19-one-simulation-one-experiment) ·
[20 Results that others can check](#20-results-that-others-can-check)

**E. In practice**: [21 In the daily work of an office](#21-in-the-daily-work-of-an-office) ·
[22 Design codes](#22-design-codes) · [23 Which check do I need?](#23-which-check-do-i-need) · [24 Limits](#24-limits) ·
[25 Common questions](#25-common-questions) · [26 Words](#26-words)

---

# A. Start here

## 1 The problem

A floor beam carries between 20 and 25 kN/m. Its span is between 5.8 and 6.2 m: the drawings are not final. Is the
stress always below the limit?

You could try a few cases. Nine cases are the nine dots in this drawing:

![A few cases, or every load and span in the ranges](civil-guide/points-or-all.svg)

The dots are fine. But what about the points between them? For one beam you know the answer: the worst case is a
corner. For a frame with twenty load cases, a water network, or a formula with ten inputs, it is not so easy to know.

Englib gives another kind of answer: **every** load and **every** span in the blue rectangle is fine. This is not
tested, it is **proved**, as a theorem is proved in mathematics.

There is a second problem. Your program calculates with rounded numbers, and programs have errors. Englib does not
trust your program. It takes the result, and checks it again with exact fractions.

## 2 What is proved, and what is not

This is the most important drawing of this guide:

![What is proved, and what stays the engineer's task](civil-guide/claims.svg)

- **Proved**: the calculation. If the formula is `w L² / 8 / W`, then its value stays below the limit, for all
  values in the ranges.
- **Proved**: the result of your program. The displacements really solve the equations of your model.
- **Not proved**: that the model fits. Is the beam really on two simple supports? Is the load right?
- **Not proved**: that the real structure is safe. This needs a design code, drawings, inspections, and you.

> Englib checks the calculation, so that you have more time for the questions that only an engineer can answer.

## 3 Install

You need Python 3.10 or later. In a terminal:

```bash
pip install "englib-cert[numpy,check]"
```

This installs two Python packages, `englib` and `englib_cert`, and the checker, a program of a few megabytes. The newest functions of this
guide need the next release; until then, use the [development version](tutorial.md#1-install).

**Units.** Englib works with plain numbers. Choose one set of units and keep it: here newtons and metres, unless a
section says otherwise. All data in this guide are invented.

## 4 The floor beam: a first proof

This is the hall of our examples. The numbers are the sections that check each part:

![The hall of this guide, and the section that checks each part](civil-guide/hall.svg)

We start with the floor beam. It is a steel beam, IPE 300, on two supports, with the same load `w` on each metre:

![A floor beam: the load, the bending moment and the stress in the section](civil-guide/beam.svg)

Write the formula of the stress as a normal Python function. Then say above it what must be true:

```python
import englib

W = 557e-6      # section modulus of the IPE 300, in m³
I = 8356e-8     # second moment of area, in m⁴

@englib.proved(w=(20e3, 25e3), L=(5.8, 6.2),
               ensures=lambda s: s <= 235e6)
def stress(w, L):
    """The largest bending stress, in Pa."""
    return w * L**2 / 8 / W

print(round(stress(22e3, 6.0) / 1e6, 1), "MPa")
```

```text
177.7 MPa
```

**Read the code.** `w` goes from 20 to 25 kN/m, and `L` from 5.8 to 6.2 m. The part after `ensures` is the
**claim**: the stress `s` is at most 235 MPa. You choose this limit. Englib does not choose it for you.

**What happened?** At the first call, Englib proved the claim for every load and every span in the two ranges. Then
the function gave its result, as always. *If the claim is true, nothing else happens.*

**The proof also guards the function.** Somebody changes the span to 6.5 m. Nothing was proved for this span, so the
call stops:

```python
try:
    stress(22e3, 6.5)
except englib.OutsideProof as e:
    print(e)
```

```text
L = 6.5 is outside the proved range, 5.8 to 6.2: nothing is proved for this call
```

## 5 When the claim is false

The beam is strong enough. Does it bend too much? The middle of the beam goes down by `5 w L⁴ / (384 E I)`. We want
at most the span divided by 250, so we look at the deflection divided by the span:

```python
@englib.proved(w=(20e3, 25e3), L=(5.8, 6.2),
               ensures=lambda r: r <= 1/250)
def sag(w, L):
    """Deflection divided by the span."""
    return 5 * w * L**3 / (384 * 210e9 * I)

try:
    sag(22e3, 6.0)
except englib.Disproved as e:
    print(e.counterexample)
    print(str(e).split(". ")[1])
```

```text
{'w': 25000.0, 'L': 6.2}
A fix that passes the check: keep w at 22610 or less (now up to 25000).
```

**Read the answer.** The claim is **false**, and Englib says where: at the largest load and the longest span. It also
gives a change that works:

![The claim on the deflection is false in one corner of the ranges](civil-guide/too-much-sag.svg)

You can now decide: a lower load, a stiffer beam, or another limit.

Three answers are possible, and they are different:

| Answer | Meaning |
|---|---|
| nothing happens | the claim is **proved** |
| `Disproved` | the claim is **false**. You get the values that break it |
| `NotProven` | Englib found **no proof**. The claim may be true or false |

Both `Disproved` and `NotProven` stop your program, so that you cannot miss them.

## 6 How it works

![From your calculation to a proved answer](civil-guide/pipeline.svg)

1. Your calculation is done with any tool. Nobody has to trust it.
2. Englib writes a **certificate**: a small file with the claim, and the numbers that show why it is true.
3. The checker, `englib-check`, calculates again with exact fractions. It says "proved", or it says what is wrong.

Why trust the checker? Its rules are proved in [Lean](https://lean-lang.org), a program that verifies mathematical
proofs. The theorem says: *if the checker accepts, the claim is true.* So a mistake in your program can
cause a refusal. It cannot cause a false "proved".

You will meet two styles in this guide:

- **the short way**, `englib.…`, for formulas and for results from numpy;
- **the long way**: a function that ends in `_certificate` writes the certificate for one kind of problem, and
  `englib.require` checks it. If it is not proved, you get an exception, as before.

---

# B. A small hall, part by part

## 7 Loads that act together

**Question.** The roof carries its own weight, people, wind and snow. Each load has a factor, and each factor may be
large or small. Which combination is the worst, and does the structure still hold?

With four loads there are already 16 corners. For each part of the structure, another one may be the worst: wind can
even help in one place and harm in another.

We look at two places of the frame. For each load, a frame program gave the bending moment there, in kNm:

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

`F("1.35")` is the exact fraction 135/100. Use it, or a text such as `"1.35"`, where a number must be exact.

## 8 The column: does it buckle?

**Question.** A thin column under a load can bend out suddenly. This is *buckling*. Is our load far enough from it?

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

## 9 The roof truss

**Question 1.** Does the truss hold its shape at all? Four bars with pins at the corners fold like a cardboard box. A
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

**Question 2.** Is each bar strong enough? This is the roof truss, 8 m long and 1 m high, with 50 kN at each upper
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

## 10 The whole frame: how much can it carry?

**Question.** Steel can bend a lot before it breaks. So a frame does not fall when *one* point reaches its limit. How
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

## 11 Reinforced concrete

**Question.** How large a moment does a concrete section carry? And does it warn before it fails?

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

## 12 Footing and retaining wall

**Question.** Can the ground carry the column? The load does not stand exactly in the middle, so it presses more on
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

---

# C. Results of your programs

## 13 Is the answer of my program right?

**Question.** Your program solved `K u = f` and gives the movements `u`. Are they right? Are they below the limit?

Beside the hall stands an office building with three floors. The wind pushes it:

![How far each floor moves in the wind](civil-guide/sway.svg)

`K` is the stiffness matrix from your program, here in N/m. The top may move by at most 9 m / 500 = 18 mm:

```python
import numpy as np

K = 1e6 * np.array([[60, -30, 0], [-30, 55, -25], [0, -25, 25]])
wind = np.array([30e3, 45e3, 60e3])
u = np.linalg.solve(K, wind)
print(np.round(1000 * u, 1), "mm")

englib.solve(K, wind, u, limit=9 / 500)       # silent: proved
try:
    englib.solve(K, wind, u, limit=0.010)
except englib.NotProven as e:
    print(e)
```

```text
[ 4.5  8.  10.4] mm
K u = f (3 unknowns) within limits: entry 3: |v| plus the error bound is 0.010400; the limit is 0.010000
```

**Read the answer.** Englib does not solve the system again. It proves how far `u` can be from the exact solution, adds
this to `u`, and compares the sum with the limit. So 18 mm is proved. A limit of 10 mm is refused, because the top moves by 10.4 mm.

**Try it on your own program.** Any program that gives you `K`, `f` and `u` can be checked in this way.
`K` may also be a large sparse matrix; see [`sparse-system`](kinds/sparse-system.md).

**Not covered.** That `K` describes the building. This is the "model" in the drawing of section 2.

## 14 Will it shake?

**Question.** A fan turns all day on the roof. If it turns as fast as the building likes to swing, the movements can
grow very large. Is every **natural frequency** far enough from the fan?

![Natural frequencies of the building, and the frequencies of two machines](civil-guide/frequencies.svg)

```python
M = np.diag([25e3, 25e3, 20e3])               # mass of each floor, kg

fan_a = englib.frequencies(K, M, avoid=[(4.5, 5.5)])
print(fan_a.summary.split("; counted")[0])
try:
    englib.frequencies(K, M, avoid=[(6.5, 7.1)])
except englib.NotProven as e:
    print(str(e).split(": ")[-1])
```

```text
frequency 1 in [2.574802, 2.574808) Hz; frequency 2 in [6.808170, 6.808184) Hz; frequency 3 in [9.757107, 9.757127) Hz
some natural frequency may lie in the band [6.500000, 7.100000] Hz
```

**Read the answer.** Each natural frequency is caught between two close numbers. Because they are *counted*, you also
know that none is missing: a program that searches for frequencies can overlook one. Fan A is fine. Fan B is not.

## 15 A water network

**Question.** A tank feeds a network of pipes with two loops. Do the calculated flows really fit?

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

## 16 More checks

Englib has many more checks for civil engineering. Each has a page with its claim, its limits and an example:

| Topic | Checks |
|---|---|
| Beams and floors | [`beam`](kinds/beam.md), [`joists`](kinds/joists.md), [`polygon-section`](kinds/polygon-section.md) (area and stiffness of any section) |
| Frames | [`frame`](kinds/frame.md), [`space-frame`](kinds/space-frame.md), [`frame-removal`](kinds/frame-removal.md) (one column is lost), [`plastic-collapse`](kinds/plastic-collapse.md) |
| Earthquakes | [`storeys`](kinds/storeys.md), [`frame-ductile`](kinds/frame-ductile.md), [`frame-capacity-design`](kinds/frame-capacity-design.md), [`modal-combination`](kinds/modal-combination.md) |
| Cables and slopes | [`cable`](kinds/cable.md), [`dry-slope`](kinds/dry-slope.md) |
| On the site | [`lifts`](kinds/lifts.md) (crane loads), [`clash`](kinds/clash.md) (parts of a building model in the same place), [`crew-duration`](kinds/crew-duration.md) |
| People | [`evacuation`](kinds/evacuation.md), [`egress-width`](kinds/egress-width.md) |
| Surveying | [`levelling-loop`](kinds/levelling-loop.md), [`helmert-fit`](kinds/helmert-fit.md), [`trilateration`](kinds/trilateration.md) |

[Examples by problem](examples-by-problem.md) lists all examples, by the question they answer.

---

# D. For researchers

## 17 A model and a few real tests

**Question.** I have a model for the settlement of a footing, and money for three load tests. What can I claim about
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

**Many inputs, and few tests?** First find the inputs that matter. Seven settings can be screened with eight tests, if
you change several at once in the right way. The price is that some effects cannot be told apart.
[`design-of-experiments`](kinds/design-of-experiments.md) says exactly which ones, *before* you make the tests.
[`optimal-design`](kinds/optimal-design.md) says how far your plan is from the best one.

## 18 Is the mesh fine enough?

**Question.** My finite element result changes when I refine the mesh. How far is it still from the exact value?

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

**This is an estimate, not a proved limit.** The checker proves that the calculation follows the published rule. For real,
proved limits of the error of some elements, see [`elastic-tri-error`](kinds/elastic-tri-error.md) (plane parts) and
[`elastic-brick-error`](kinds/elastic-brick-error.md) (solids).

## 19 One simulation, one experiment

**Question.** The simulation gives 17.5 mm, the experiment 18.1 mm. How wrong can the *model* be?

The difference of 0.6 mm is not the whole answer. The mesh, the inputs and the measurement have errors too:

```python
from englib_cert import validation_comparison_certificate

def compare(limit):
    return englib.require(validation_comparison_certificate(
        simulation="17.5", data="18.1", u_num="0.06",
        u_input="0.4", u_data="0.3", max_model_error=limit))

print("proved:", compare("1.4").ok)
try:
    compare("1.0")
except englib.NotProven as e:
    print(str(e).split("; ")[0])
```

```text
proved: True
validation-comparison: model error bound: U_val + |E| ≈ 1.160000 (U_val ≈ 0.560000, E = -0.6), above maxModelError = 1
```

**Read the answer.** The error of the model is at most the difference plus all the uncertainties. So the simulation
cannot claim more than this one experiment allows. The page
[`validation-comparison`](kinds/validation-comparison.md) gives the rule and its source.

## 20 Results that others can check

A paper says "the frame carries 1.99 times the load". Can the reader check it? Usually only by doing all the work again.

Put the certificate beside the paper. Any reader can then check the result in seconds, without your program:

```bash
englib-check frame.json
```

Three habits help:

- save the certificate with your data: `result.save("frame.json")`;
- say in the paper which claim was proved, and **what was assumed**: `print(englib.report())` lists both;
- give the version of Englib that you used.

Your own program, in any language, can write certificates too. They are JSON files with fractions such as `"3/4"`. See the
[certificate format](certificate-format.md) and the [examples](../examples/README.md) in C++, Fortran, Java, Rust and
TypeScript. You can also [add a model](beginners-guide.md) with its proof.

---

# E. In practice

## 21 In the daily work of an office

![Proofs in the daily work of an office](civil-guide/workflow.svg)

You keep your way of working. You add the claims beside the calculation. When a load changes, you run it again. If a
claim is not true any more, the program stops.

At the end, print the report:

```python
report = englib.report()
print(len(report.proved), "proved,", len(report.failed), "not proved")
for line in report.assumed[:3]:
    print("-", line)
```

```text
15 proved, 12 not proved
- the calculation in exact arithmetic: the rounding of the program that computes the formula is not covered
- the formula is the right model
- the input ranges cover the real values
```

The refused claims here are the ones that this guide made false on purpose. The last lines are what the proofs
**take for granted**. Read them with a colleague: they are the questions that no program can answer for you.

**A colleague uses a spreadsheet?** Take the formula and the ranges from it, and write them as in section 4. The
spreadsheet stays as it is.

**MATLAB or Octave?** The functions `englib.solve`, `englib.frequencies` and others exist there too: see
[daily usage](daily-usage.md#matlab-and-octave).

## 22 Design codes

**Englib does not replace Eurocode, ACI or any other design code.** A proof says that a calculation is right. A design
code says which calculation you must do, and with which factors.

Two things are possible:

- **use the numbers of your code as inputs**, as in this guide: factors, limits, strengths;
- **write a rule of the code as a check**, with [`design-code`](kinds/design-code.md). You give the standard, its
  edition and the clause. The check then holds for every input in the ranges. *The copy of the rule must be reviewed
  by a qualified person.* The checker cannot know if you copied it correctly.

## 23 Which check do I need?

![Your question, the check, and the section that explains it](civil-guide/chooser.svg)

If your problem is not there, look at [examples by problem](examples-by-problem.md). If you have a formula, you can
always start with `englib.proved`.

## 24 Limits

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

## 25 Common questions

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

## 26 Words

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
