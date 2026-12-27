# Machine learning in Englib: the complete guide

A trained neural network is a long calculation. Englib can prove facts about that calculation: for example,
that a pump monitor never raises a false alarm while the vibration is low, whatever the flow. This guide
explains what can be proved, how it works, how to do it in Python, and where it stops.

**What you need to know already**: what machine learning is, and that a neural network turns input numbers
into output numbers through layers of weights. Everything else is explained here before it is used. You do
not need to know Lean, or any proof method.

**How to read it**

| Part | What you find there |
|---|---|
| [A. The idea](#a-the-idea) | what a proof about a network is, and the few words we need |
| [B. How it works, by hand](#b-how-it-works-by-hand) | the three methods, on a network so small that you can check every number |
| [C. How to use it](#c-how-to-use-it) | a pump monitor, followed step by step in Python |
| [D. The theory in detail](#d-the-theory-in-detail) | the same methods for any network, with their formulas and their cost |
| [E. The proofs in Lean](#e-the-proofs-in-lean) | how to read the theorems, and where to find them |
| [F. Limits and outlook](#f-limits-and-outlook) | what is not covered, common questions, the state of the art |

Parts A to C are meant to be read in order. Parts D to F can wait, and you can open them where you need
them.

There is a [PDF of this guide](https://englib-community.github.io/Englib/machine-learning.pdf) with pages of
the size of a reMarkable 2. All the data are invented. The Python code is run by the project's tests, and
the results shown are its real output.

*State of the project: 27 December 2026, development version after 0.9.4. Release 0.9.4 has three of the twenty-five checks: `relu-bounds`, `relu-proof` (one claim on a box) and `relu-float-bounds`. The others, and the short way of part C,
need the development version until the next release.*

## Contents

**A. The idea**: [1 Tests and proofs](#1-tests-and-proofs) · [2 The words we need](#2-the-words-we-need) ·
[3 Who finds, who checks](#3-who-finds-the-proof-and-who-checks-it) · [4 What is proved, and what is
not](#4-what-is-proved-and-what-is-not)

**B. How it works, by hand**: [5 A tiny network](#5-a-tiny-network) · [6 Ranges](#6-first-method-ranges) ·
[7 Lines](#7-second-method-lines) · [8 Cases](#8-third-method-cases) · [9 The three methods
together](#9-the-three-methods-together)

**C. How to use it**: [10 The pump monitor](#10-the-example-a-pump-monitor) · [11
Install](#11-install-and-load-a-network) · [12 A first proof](#12-a-first-proof-with-ranges) · [13 A
stronger proof](#13-a-stronger-proof-with-cases) · [14 VNN-LIB files](#14-properties-in-vnn-lib-files) · [15
Trends](#15-trends-and-sensitivity) · [16 The device](#16-from-the-exact-network-to-the-device) · [17 Error
rate](#17-how-often-is-it-wrong) · [18 Not answering](#18-knowing-when-not-to-answer) · [19 Larger
networks](#19-convolutions-and-larger-networks) · [20 Networks too large to
prove](#20-networks-too-large-to-prove) · [21 A network that steers a
machine](#21-a-network-that-steers-a-machine) ·
[22 Decision trees](#22-decision-trees-and-boosted-ensembles) · [23 A model in
service](#23-a-model-in-service) ·
[24 Choose a check](#24-choose-the-right-check)

**D. The theory in detail**: [25 Notation](#25-notation) · [26 Ranges](#26-ranges-in-general) · [27
Lines](#27-lines-in-general) · [28 Multipliers](#28-the-other-evidence-multipliers) · [29
Cost](#29-what-can-always-be-proved-and-at-what-cost) · [30 Slopes](#30-slopes) · [31
Rounding](#31-rounding) · [32 Integers](#32-integers-and-changed-networks) · [33 Statistics](#33-statistics)

**E. The proofs in Lean**: [34 Reading Lean](#34-reading-lean) · [35 One theorem from end to
end](#35-one-theorem-from-end-to-end) · [36 Map of the theorems](#36-map-of-the-theorems)

**F. Limits and outlook**: [37 Limits](#37-limits) · [38 Common questions](#38-common-questions) · [39 State
of the art](#39-the-state-of-the-art-and-what-comes-next) · [40 Glossary](#40-glossary) · [41
References](#41-references)

---

# A. The idea

## 1 Tests and proofs

You test a network by giving it inputs and looking at its answers. If all the answers are right, you know
that the network is right *at these inputs*. Between them, you do not know. This is a real concern: a change
of the input too small to notice can change the answer of a network
([arXiv:1312.6199](https://arxiv.org/abs/1312.6199)).

A **proof** is about a whole set of inputs at once. For example: "for every flow, and every vibration
between 0 and 3 mm/s, the monitor answers *normal*". There are infinitely many such inputs, and none is left
out.

![Tests look at points, a proof covers the whole set](ml-guide/test-or-proof.svg)

How can a computer say something about infinitely many inputs? It does not try them. It calculates with
*ranges* and *inequalities* in place of numbers. Part B shows how, on an example that you can do by hand.

Tests and proofs answer different questions, and you need both:

- a **test** shows how the network behaves on typical inputs, and finds faults;
- a **proof** excludes one precise fault on a whole set of inputs.

## 2 The words we need

We use these words in the same sense everywhere in the guide. The examples come from the pump monitor of
part C.

| Word | Meaning | Example |
|---|---|---|
| **score** | one output number of the network; a classifier has one for each class, and the largest wins | *normal* 2.29, *alarm* −2.09 |
| **margin** | the score of the answer we want, minus the score of the other answer; above 0, we get the answer we want | 2.29 − (−2.09) = 4.38 |
| **box** | the set of inputs we look at: a lowest and a highest value for each input | flow from 0 to 1, vibration from 0 to 0.3 |
| **claim** | the sentence to prove, about every input of the box | "the margin is at least 0" |
| **counterexample** | one input of the box for which the claim is false | |
| **range** | a lowest and a highest value between which a number is sure to stay; we write `[lowest, highest]` | the margin is in `[−8.6, 25.9]` |

One more thing to keep in mind is the difference between a **true range** and a **proved range**. The true
range of an output holds exactly the values that the output takes on the box. Usually nobody knows it. The
proved range is what a method could show. It always contains the true range, but it may be wider.

This explains the three things that can happen to a claim:

![Proved range, true range and claim: three situations](ml-guide/verdicts.svg)

In the second case the claim is true, and yet the method cannot show it. So a refusal means "**not shown**".
It does not mean "false". To know that a claim is false, you need a counterexample. To get out of the second
case, you need a more precise method, and the guide presents three of them.

## 3 Who finds the proof, and who checks it

Finding a proof can be hard. It may take a clever search, a graphics processor, and calculations with
rounding. Checking a proof that somebody gives you is much simpler. Englib keeps the two jobs apart:

![The path from a trained network to a proved claim](ml-guide/pipeline.svg)

1. **Your side.** You have a trained network. A Python function of Englib, or any other program, searches
   for a proof of your claim.
2. **The certificate.** The result is written to a JSON file, called a *certificate*. It contains the
   weights of the network, the box, the claim, and the *evidence*: the information that makes the claim easy
   to check.
3. **The checker.** The program `englib-check` reads the certificate and does the calculation again, with
   exact fractions and without any rounding. It answers *accepted*, or *refused* with a reason.
4. **The theorem.** Is the checker itself right? This is proved, once and for all, in
   [Lean](https://lean-lang.org), a language in which a computer verifies every step of a proof. The theorem
   says: *if the checker accepts a certificate, its claim is true*.

The consequence is important. If the training, the search or our Python code contains a mistake, you may get
a refusal. You cannot get a false "accepted".

Englib has twenty-five kinds of claims about machine learning. We call each kind a **check**, and give it a
name such as `relu-bounds`. Section 24 lists them all.

## 4 What is proved, and what is not

A claim can be about four different things:

![Four levels of claims about a network](ml-guide/claims.svg)

| The claim is about | What you get | What you must take care of |
|---|---|---|
| **the network as a function** (exact arithmetic) | a theorem for **every** input of the box | that the weights and the box are the right ones |
| **the network as it runs** (with rounding, or in integers) | a theorem for every input of the box | that the device calculates as stated |
| **the network on data** | a statement with a probability | that the sample is a fair one |
| **the network in the real world** | nothing | tests, standards, engineering judgement |

So a proof is always about a *model*: the numbers in the certificate, and the box you chose. Nothing here
says that a real pump, car or aircraft is safe. See the [disclaimer](../DISCLAIMER.md).

---

# B. How it works, by hand

Here are the three methods that everything else rests on. We use a network so small that you can check each
number with a pencil.

## 5 A tiny network

A **neuron** does two things. It adds up its inputs, each multiplied by a weight. Then, in most hidden
layers, it applies the function **ReLU**, which keeps a positive number and replaces a negative one by 0:

> `ReLU(z) = max(0, z)`.

![One neuron: a weighted sum, then ReLU](ml-guide/neuron.svg)

We write `z` for the sum, before ReLU, and `a` for the result, after ReLU. Our tiny network has two inputs,
two such neurons, and one output `y` that adds the two results:

> `z₁ = x₁ + x₂` and `z₂ = x₁ − x₂`,<br>
> `a₁ = max(0, z₁)` and `a₂ = max(0, z₂)`,<br>
> `y = a₁ + a₂`.

For one input, we just follow the arrows. With `x₁ = 1` and `x₂ = 0.5`, the output is 2:

![The tiny network at one input](ml-guide/toy-point.svg)

**The question.** Both inputs may be anything between −1 and 1. How large can `y` be?

The answer is 2, as we shall see. Try a few inputs, and you never get more. But a few inputs are a test. We
want a proof.

## 6 First method: ranges

**Idea.** Replace each number by a range, and calculate with ranges.

- `x₁` and `x₂` are both in `[−1, 1]`.
- The sum `z₁ = x₁ + x₂` is largest when both are 1, and smallest when both are −1. So `z₁` is in `[−2, 2]`.
- The difference `z₂ = x₁ − x₂` is largest when `x₁ = 1` and `x₂ = −1`. So `z₂` is also in `[−2, 2]`.
- ReLU replaces the negative values by 0. So `a₁` and `a₂` are in `[0, 2]`.
- The sum `y` is in `[0, 4]`.

![Interval propagation through the tiny network](ml-guide/toy-net.svg)

We have a first proof: **`y ≤ 4` for every input of the box**. It took one pass through the network, no more
work than calculating one output. This method is called *interval propagation*.

**Why is it not 2?** To get `y = 4`, both sums must be 2 at the same input. But `z₁ = 2` needs `x₂ = 1`, and
`z₂ = 2` needs `x₂ = −1`. A range says how large each number can be. It does not say *when*, so the method
cannot see that the two cases exclude each other.

**A remedy: cells.** Cut the box into smaller boxes, called **cells**, and do the same calculation in each.
In a small cell the ranges are narrow, and less is lost. The worst cell gives the bound for the whole box:

![The box of the tiny network cut into four cells](ml-guide/cells.svg)

Four cells give `y ≤ 3`. With 8 × 8 cells we get 2.25. More cells give a better bound, but there are quickly
too many of them: 10 parts along each of 20 inputs make 10²⁰ cells.

## 7 Second method: lines

**Idea.** Do not forget how the numbers depend on the inputs. Keep *formulas* in place of ranges.

The sums are no problem: `z₁ = x₁ + x₂` is a formula already. The difficulty is ReLU, which has a corner. So
we hold it between two straight lines. We know from the first method that `z` is in `[−2, 2]`. On this
range:

![A line above and a line below the ReLU](ml-guide/relu-lines.svg)

- **above**: the line through the two ends, `a ≤ (z + 2) / 2`. You can check it: at `z = −2` it gives 0, at
  `z = 2` it gives 2, and in between ReLU stays below;
- **below**: any line through 0 with a slope between 0 and 1, for example `a ≥ z / 4`.

To find how large `y` can be, we need the line above. Now start from the output, and go **back** to the
inputs, one layer at a time:

![Going back from the output to the inputs](ml-guide/backward.svg)

The second method proves **`y ≤ 3`** in one go, without any cells. The gain comes from the fifth line of the
drawing. There, `x₂` appears once with a plus and once with a minus, and it cancels. With ranges, this
information was lost.

Such a bound is called a **backward bound**, because we went from the output back to the inputs.

## 8 Third method: cases

Lines alone do not reach 2, because each line is above ReLU by up to 1. But where the *sign* of `z` is
known, nothing is lost:

- if `z ≤ 0`, then `a = 0` exactly;
- if `z ≥ 0`, then `a = z` exactly.

**Idea.** We do not know the sign of `z₁`, so we look at both cases. If necessary, we do the same with `z₂`:

![The proof tree of the tiny network](ml-guide/tree.svg)

Every input belongs to at least one of the three cases, and `y ≤ 2` in each. So **`y ≤ 2` for every input of
the box**. This cannot be improved, because the input `(1, 0.5)` gives exactly 2.

This drawing is called a **proof tree**. Each question about a sign is a **split**, and each case at the end
is a **leaf**. In every leaf there is a short calculation that anybody can check again. In leaf 3, it is `y
= z₁ + z₂ = (x₁ + x₂) + (x₁ − x₂) = 2 x₁ ≤ 2`.

## 9 The three methods together

![Bounds of the tiny network by method](ml-guide/toy-bounds.svg)

| Method | Strong point | Weak point |
|---|---|---|
| **ranges** | very fast, works for any operation | wide ranges, wider with each layer |
| **lines** | keeps track of what cancels | loses a little at every ReLU whose sign is unknown |
| **cases** | exact, with enough splits | the number of cases may double with each split |

In practice they work together. Ranges tell which neurons have an unknown sign. Lines give a good bound for
the output. If it is not good enough, one neuron is split, and the lines are drawn again in each case.
Usually a few splits are enough, because most neurons keep the same sign on a small box.

**What does the certificate contain?** With the first method, only the number of cells. With the other two,
the splits, and the slopes of the lower lines. The checker calculates all the rest again. A bad slope or a
useless split can only give a weaker bound, never a false one.

---

# C. How to use it

## 10 The example: a pump monitor

A small network watches a centrifugal pump. It reads two numbers, both scaled to go from 0 to 1:

- the **flow**, as a share of its range;
- the **vibration**, where 1 stands for 10 mm/s. So 0.3 means 3 mm/s.

It gives two scores, *normal* and *alarm*, and the larger one is its answer. A healthy pump vibrates least
near its best flow, and more on both sides. So the right limit for an alarm is not one number but a curve:

![Readings, the network's decision line and the box to prove](ml-guide/pump-map.svg)

Each mark is one reading. The dashed curve is the true limit. The thick line is the limit that the network
has learned. The blue rectangle at the bottom is the box that we shall use: every flow, and a vibration of
at most 3 mm/s.

The network has two inputs, two hidden layers of 4 neurons with ReLU, and two outputs. We shall ask it these
questions:

| Question | Section |
|---|---|
| Can it raise a false alarm while the vibration is at most 3 mm/s? | 12, 13, 14 |
| Does more vibration always bring it closer to an alarm? | 15 |
| Is all this still true on the device, with rounding or 8-bit integers? | 16 |
| How often is it wrong? | 17 |
| When should it leave the decision to a person? | 18 |

**Two ways to write each example.** The package `englib` is the short way, for daily work: you write the claim
beside your code, and an exception tells you when it is not proved. The package `englib_cert` is the long way: you
write the certificate yourself, and see what is inside. We use the short way where only the answer matters, and
the long way where a section explains what a certificate holds. The text always says which one it is. The short way
covers networks, design formulas, error rates and few tests. For the other checks of this guide, there is only the
long way.

## 11 Install and load a network

You need two programs: a Python package that *writes* certificates, and the checker that *verifies* them.
The checker is one native program of a few megabytes. This command installs both:

```bash
pip install "englib-cert[numpy,check]"
```

Many checks of this guide are newer than the last release. To try them, build the development version once
(about 5 GB of downloads, see the [tutorial](tutorial.md)):

```bash
git clone https://github.com/englib-community/Englib && cd Englib
lake exe cache get && lake build
export PYTHONPATH=$PWD/python ENGLIB_HOME=$PWD
```

**Write down the network.** For Englib, a network is a list of layers, and each layer is a pair *(weights,
biases)*. There is one row of weights for each neuron. ReLU is applied between the layers, and not after the
last one.

The numbers are fractions (`F` in the code). So `0.1` is exactly 1/10, and not the nearest number that the
computer can store. The weights below were trained by [`pump.py`](ml-guide/pump.py).

The function `englib.network` makes a network that Englib can **run** and **prove things about**. We also give
names to the inputs and the outputs, in their order:

```python
from fractions import Fraction as F
import englib

RAW = [  # (weights, biases) of each layer
    ([["2.41", "-0.7"], ["-0.4", "1.42"],
      ["-0.16", "-0.27"], ["1.08", "1.94"]],
     ["0.28", "0.84", "0.4", "-0.4"]),
    ([["-0.65", "0.98", "-0.16", "1.16"],
      ["-0.43", "0.64", "-0.11", "0.76"],
      ["-1.77", "-0.27", "0.25", "-1.71"],
      ["1.6", "-0.85", "0.04", "-0.27"]],
     ["0.17", "0.2", "4.04", "0.35"]),
    ([["-1.17", "-0.77", "1.76", "1.3"],
      ["1.17", "0.77", "-1.76", "-1.3"]],
     ["0.57", "-0.37"])]
NET = [([[F(w) for w in row] for row in W], [F(v) for v in b])
       for W, b in RAW]
NAMES = dict(inputs=["flow", "vibration"], outputs=["normal", "alarm"])
monitor = englib.network(NET, **NAMES)

y = monitor(0.5, 0.2)
print(f"normal {y.normal:.2f}, alarm {y.alarm:.2f}")
print("answer:", y.largest)
```

```text
normal 2.29, alarm -2.09
answer: normal
```

At a flow of 0.5 and a vibration of 2 mm/s, *normal* has the larger score, with a margin of 4.38.

**Which arithmetic is this?** The call runs the network with the usual numbers of Python, in a format called
**binary64** (section 16). So the weights are first rounded to this format. Englib runs the network itself, one
rounded operation after the other, because the proofs below are about exactly this calculation.

**With PyTorch**, give the model itself (a `Sequential` of usual layers), or the path of an ONNX file. A number
stored by the computer is a fraction too, so nothing is rounded: the format is then that of the model, and binary32 for
an ONNX file.

<!-- not run -->
```python
monitor = englib.network(model.eval(), **NAMES)
monitor = englib.network("pump.onnx", **NAMES)
```

If you train the model again, call `englib.network` again: a call of the old one raises an exception.

If your program scales the inputs before the network, that scaling belongs to the calculation. Either
include it in the first layer, or give the box in scaled units, as we do here.

## 12 A first proof, with ranges

**Question.** Can the monitor raise a false alarm while the vibration is at most 3 mm/s?

**Claim.** For every flow from 0 to 1 and every vibration from 0 to 0.3, the margin "normal − alarm" is at
least 0.

### The short way

Write the claim above the function that uses the network:

```python
@englib.proved(flow=(0, 1), vibration=(0, 0.3),
               ensures=lambda y: y.normal >= y.alarm)
def answer(flow, vibration):
    return monitor(flow, vibration)

print(answer(0.5, 0.2).largest)
try:
    answer(0.5, 0.4)
except englib.OutsideProof as e:
    print(e)
```

```text
normal
vibration = 0.4 is outside the proved range, 0 to 0.3: nothing is proved for this call
```

**Read it line by line.**

- `flow=(0, 1)` and `vibration=(0, 0.3)` are the ranges of the inputs: the box.
- `ensures` states the claim. `y` stands for the output of the function.
- The **first call** searches a proof and lets the checker verify it. If the claim is not proved, the call raises
  an exception. If it is proved, nothing special happens: you get the answer of the network.
- The proof is stored in a file, in the folder `englib_proofs`. Keep it with your program. The next time, it is
  found there, and nothing is searched.
- **Each call** checks that the inputs are in the box. A vibration of 0.4 is not, so nothing is proved for it, and
  the call raises `OutsideProof`. A proof is only about its box, and this check keeps you inside.
- You can also give **columns** of numbers, from numpy or pandas. Then every row is calculated, and the exception
  names the first row that is outside.

The function must return the output of the network as it is. What you do with the answer, for example to stop the
pump, comes after the call.

**What the short way hides.** Englib chose the check by itself, and the proof includes the rounding of the
computer. What it still takes for granted is in the report:

```python
for line in englib.report().assumed[:4]:
    print("-", line)
```

```text
- the program rounds every product of an affine map to nearest in binary64, rounds every partial sum of an affine map to nearest in binary64, every entry of a sum of two vectors and every product of a leaky ReLU to nearest in binary64 (does not flush subnormal numbers to zero, no other intermediate format, no approximate operations), and computes ReLU and max pooling exactly
- the operations and weights are those of the deployed network (the checker trusts them)
- the input box is that of the numbers the network reads: the rounding of a measurement before that is not included
- whether the network is an accurate model is a validation question
```

Now we look inside, with the long way.

### The same with certificates

**Prepare.** The margin is a single number, so we make a network that gives it directly: in the last layer,
we subtract the row of *alarm* from the row of *normal*. This is better than two separate ranges for the two
scores, because these would forget that the scores move together.

**Look first, then ask.** The function `relu_bounds` calculates the proved range of the output, by the
method of section 6. We try it with more and more cells: `[8, 4]` means 8 parts along the flow and 4 along
the vibration.

The function `ask` is a small helper for this guide: it sends certificates to the checker, and prints the
answers.

```python
from englib_cert import (check, relu_bounds,
                         relu_bounds_certificate)

def ask(*certificates):
    """Check certificates and print one line for each."""
    for r in check(list(certificates)):
        print("ACCEPTED" if r.ok else "REFUSED ", r.verdict if r.ok
              else r.error)

last_w, last_b = NET[-1]
MARGIN = NET[:-1] + [([[n - a for n, a in zip(*last_w)]],
                      [last_b[0] - last_b[1]])]
LOW, HIGH = [0, 0], [1, F("0.3")]      # flow, vibration

for splits in ([1, 1], [8, 4], [32, 4]):
    low, high = relu_bounds(MARGIN, LOW, HIGH, splits)
    print(splits, f"margin between {float(low[0]):.2f}"
                  f" and {float(high[0]):.2f}")

claim = dict(layers=MARGIN, input_low=LOW, input_high=HIGH,
             output_low=[0], output_high=[30])
ask(relu_bounds_certificate(**claim),
    relu_bounds_certificate(**claim, splits=[32, 4]))
```

```text
[1, 1] margin between -8.58 and 25.83
[8, 4] margin between -1.21 and 13.81
[32, 4] margin between 0.19 and 12.38
REFUSED  outputLow[0]: the propagated bound -8.580091 on the cell from [0, 0] to [1, 0.3] is below the claimed 0; a finer split (splits) may tighten it
ACCEPTED bounded
```

**Read the answer.** The first certificate uses one cell. The proved range goes down to −8.58, so the claim
is not shown, and the checker says where it fails. The second one cuts the box into 32 × 4 = 128 cells. Now
the lowest proved margin is above 0, and the claim is accepted.

This is the second situation of section 2: the claim was true all the time, but the first method was too
coarse. The next drawing shows how slowly the bound improves with the number of cells:

![Proved least margin against the number of cells](ml-guide/splits.svg)

**Stay where the network was trained.** Outside the range of its training data, a network can answer
anything. If you give the training inputs, the checker refuses a box that goes outside their range:

```python
grid = [[F(i, 10), F(j, 10)] for i in range(11) for j in range(11)]
ask(relu_bounds_certificate(layers=MARGIN, input_low=[0, 0],
        input_high=[1, F("1.2")], training=grid))
```

```text
REFUSED  inputLow, inputHigh: the box goes outside the range of the training inputs (a network is not validated there)
```

This looks at one input at a time. It does not detect an unusual *combination* of usual values.

## 13 A stronger proof, with cases

Now the same question with the second and third methods, lines and cases. In the short way you write only a
stronger claim, `ensures=lambda y: y.normal - y.alarm >= 0.8`, and Englib takes these methods by itself. Here we
use the long way, to see the certificate. The function `relu_proof_certificate` searches for a proof tree.

**How to write the claim.** This check writes every claim in one form: *a weighted sum of the outputs is at
most a bound*. The outputs are *(normal, alarm)*. We want "normal − alarm is at least 0.8". Multiplied by
−1, this is "alarm − normal is at most −0.8". So the weights are `[-1, 1]` and the bound is `−0.8`:

```python
from englib_cert import relu_proof_certificate

proof = relu_proof_certificate(
    layers=NET, input_low=LOW, input_high=HIGH,
    objective=[-1, 1], bound=F("-0.8"))    # margin at least 0.8
ask(proof)

tampered = dict(proof, bound="-19/20")     # claim more: 0.95
print("tampered:", "accepted" if check([tampered])[0].ok else "refused")
```

```text
ACCEPTED proved
tampered: refused
```

**Read the answer.** The margin is at least 0.8, not only 0. The search needed three splits, so the tree has
four leaves, where the first method needed 128 cells for less. The checker needs about a hundredth of a
second.

The last two lines are an experiment. We take the finished certificate and change its claim to 0.95. The
evidence does not support this, and the checker refuses it. This is what "the search is not trusted" means
in practice.

### When the claim is false

If the search finds an input for which the claim is false, it raises an exception with this input. In the short way
this is `englib.Disproved`. Englib first runs the network at this input, to be sure. We use that to look for the
highest vibration without a false alarm. There is no function to guard here, only a question. So we ask it once, with
`englib.prove`:

```python
for top in (0.32, 0.33, 0.34):
    try:
        englib.prove(monitor, lambda y: y.normal >= y.alarm,
                     flow=(0, 1), vibration=(0, top))
        print(top, "proved: no alarm")
    except englib.Disproved as e:
        x = e.counterexample
        print(top, f"false alarm at flow {x['flow']:.2f},"
                   f" vibration {x['vibration']:.2f}")
```

```text
0.32 proved: no alarm
0.33 proved: no alarm
0.34 false alarm at flow 0.53, vibration 0.34
```

So the monitor is silent for certain up to 3.3 mm/s, and not up to 3.4 mm/s. This number can go into a
design review: it can be compared with the requirement.

`englib.prove` stores nothing and guards no calls. For a function in a program, use `@englib.proved`.

There is a second exception, `englib.NotProven`: no proof was found, and no such input either. Then you do not know:
the claim may be true or false (section 2).

### Richer questions

The same functions also take other claims. In the short way, `y` is the output, and an input is named as a second
parameter:

| You want | The short way, in `ensures` | `relu_proof_certificate` |
|---|---|---|
| several claims at once | `(…) & (…)`, or a list of claims | `claims=[(objective, bound), …]` |
| one output beats all the others | `y.wins("normal")` | the same, one claim for each other output |
| at least one of several claims, at each input | the same with a vertical bar, see below | `any_of=[…]` |
| a set of inputs that is not a box, by conditions `a · x ≤ b` | not available | `input_constraints=[(a, b), …]` |

Write each comparison in parentheses, and use `&` and `|`, not `and` and `or`. Python cannot pass these two words
to Englib, so they raise an exception.

The third line lets you say *if … then …*. Take this sentence: "**if** there is an alarm, **then** the
vibration is at least 0.3". It means the same as "at every input, there is no alarm **or** the vibration is
at least 0.3":

```python
p = englib.prove(monitor, lambda y, vibration:
                     (y.normal >= y.alarm) | (vibration >= 0.3),
                 flow=(0, 1), vibration=(0, 1))
print("proved:", p.ok)
```

```text
proved: True
```

This holds on the whole range of the inputs. The page [`relu-proof`](kinds/relu-proof.md) describes all the
options.

## 14 Properties in VNN-LIB files

Verification tools share a text format for properties, [VNN-LIB](https://www.vnnlib.org). It is used in
their yearly competition ([arXiv:2611.24114](https://arxiv.org/abs/2611.24114)). If you receive such a file,
you need not translate it: the checker reads the text itself.

One convention may surprise you. The file describes the **counterexample**, that is, what must *not* happen.
The property holds when nothing fits the description. The answer is then `unsat`, for "cannot be satisfied".
If something fits, the answer is `sat`.

In this file, `X_0` and `X_1` are the inputs, `Y_0` and `Y_1` the outputs:

```python
PROPERTY = """
(declare-const X_0 Real)   ; flow
(declare-const X_1 Real)   ; vibration
(declare-const Y_0 Real)   ; normal
(declare-const Y_1 Real)   ; alarm
(assert (>= X_0 0.0)) (assert (<= X_0 1.0))
(assert (>= X_1 0.0)) (assert (<= X_1 0.3))
(assert (>= Y_1 Y_0))      ; what must not happen: an alarm
"""
print(englib.vnnlib(monitor, PROPERTY).verdicts[0])

try:
    englib.vnnlib(monitor, PROPERTY.replace("0.3)", "0.4)"))
except englib.Disproved as e:
    print("sat: flow {X_0:.3f}, vibration {X_1:.3f}".format(
        **e.counterexample))
```

```text
unsat
sat: flow 0.544, vibration 0.374
```

With a vibration up to 0.3, the property is proved. With 0.4, the search finds a false alarm.

Three warnings:

- the property is about the network **in exact arithmetic**, without rounding (section 16);
- some files describe the *wanted* outputs instead. The text cannot tell you which it is, so read it;
- Englib accepts a part of the language, described on the page [VNN-LIB properties](vnnlib.md).

### Both files as they are

Above, the network came from Python. The check [`onnx-vnnlib-proof`](kinds/onnx-vnnlib-proof.md) goes one step
further. The
certificate names a network file in the ONNX format and a property file, each with its fingerprint, and **the
checker
reads both files itself**. Nothing between your files and the verdict has to be trusted.

It also reads the newer version 2.0 of the language, in which one property may speak of **two networks**. In
this example,
two small networks predict the stopping distance of a vehicle. The second one has rounded weights. The
property says that
their answers never differ by more than 0.1. In the short way, give the paths of the files:

```python
from englib_cert import ENGLIB_HOME

folder = ENGLIB_HOME / "examples/certificates/onnx"
two = englib.vnnlib({"exact": folder / "stopping.onnx",
                     "coarse": folder / "stopping_coarse.onnx"},
                    folder / "stopping_close.vnnlib")
print(two.verdicts[0])
```

```text
unsat
```

We tried 431 problems of the yearly competition, from the families with networks that are small enough, with
two minutes of processor time to search for each. 221 were proved, for 175 a counterexample was found, and 35
had no answer. For each answer, at most one of the 13 tools whose answers
are published says the opposite. The page of [`onnx-vnnlib-proof`](kinds/onnx-vnnlib-proof.md) has the results by family.

## 15 Trends and sensitivity

**Question.** With the flow fixed, does more vibration always bring the monitor closer to an alarm? In other
words, does the margin always fall when the vibration rises? A monitor that breaks this trend somewhere
would be hard to defend.

**Idea.** We need the *slope* of the margin: by how much it changes when an input changes. If the slope with
the vibration is below 0 everywhere, the trend is proved. As before, the check calculates a range, here a
range of slopes.

In the short way, name the input, the direction, and the quantity:

```python
fall = englib.trend(monitor, "vibration", "falls",
                    of=lambda y: y.normal - y.alarm,
                    flow=(0, 1), vibration=(0, 1))
print(fall.ok, "-", fall.summary)
```

```text
True - shown in each of 16 boxes that cover the ranges
```

**Read the answer.** On the whole range at once, the proved range of the slope goes from −34.6 to 3.0. It still
contains positive values, so the trend is not shown. Englib then cuts the box into smaller ones, until the trend is
shown in each of them. Twelve equal boxes are enough too:

![Greatest slope on each of the twelve boxes](ml-guide/slopes.svg)

The last step, from the boxes to the whole range, is not in the certificates, and it is short. Fix the flow, and
raise the
vibration from box to box. The margin falls in each box, so it falls all the way.

The trend is proved for the network in exact arithmetic. On a device, two results that are very close may come in
the wrong order, because of rounding (section 16).

**Sensitivity.** The same check tells how far the output can move when an input is a little wrong. For this we
use the long way. The check reads the network as a list of operations, called **nodes**. That is the more general
form, and we use it again in section 19. We add one more operation, which calculates the margin, and ask near the
usual working point:

```python
from englib_cert import net_graph_slopes_certificate

nodes = [*monitor.nodes,
         {"op": "dense", "weights": [[1, -1]], "bias": [0]}]
c = net_graph_slopes_certificate(
    nodes=nodes, input_low=[F("0.4"), F("0.1")],
    input_high=[F("0.6"), F("0.3")], lipschitz=True)
per_flow, per_vibration = map(float, c["lipschitz"][0])
print(f"at most {per_flow:.1f} per unit of flow,"
      f" {per_vibration:.1f} per unit of vibration")
ask(c)
```

```text
at most 12.4 per unit of flow, 30.2 per unit of vibration
ACCEPTED slopes bounded
```

A vibration sensor that is wrong by 0.01, that is 0.1 mm/s, moves the margin by at most 0.01 × 30.2 = 0.31
there. Such a limit on the change of the output is called a **Lipschitz bound**.

## 16 From the exact network to the device

So far, the network calculated without any rounding. A real device rounds after every operation. The
difference is small, but it exists, and methods that ignore it can be fooled on purpose
([arXiv:2003.03021](https://arxiv.org/abs/2003.03021),
[arXiv:2506.01054](https://arxiv.org/abs/2506.01054)).

**Idea.** We have proved a margin of at least 0.8, more than the 0 that we need. This is a *budget* for
rounding. Suppose that the margin on the device never differs from the exact one by more than 0.8. Then the
device never raises a false alarm in the box either.

We call the largest possible difference between two versions of a network, at the same input, the **gap**:

![The proved margin must be larger than the gap](ml-guide/rounding.svg)

### Number formats

Devices store numbers in different formats. Fewer bits mean less memory and more speed, but larger rounding
errors:

| Format | Bits | Rounding error of one operation, relative | Typical use |
|---|---|---|---|
| binary32 | 32 | 0.000 006 % | processors, graphics cards |
| binary16 | 16 | 0.05 % | graphics cards, small devices |
| bfloat16 | 16 | 0.4 % | accelerators for machine learning |
| int8 | 8 | depends on the scale, see below | microcontrollers, phones |

People also change the network itself to make it smaller. *Pruning* replaces small weights by 0. Others
round the weights. Here too there are two versions of a network, and a gap between them.

The next code calculates the gap of each version. Rounding may move both scores, so we add their two gaps:

```python
from englib_cert import (prune_layers, relu_equivalence,
                         relu_float_gap, round_layers)

box = (LOW, HIGH, [32, 4])
def report(name, gaps):
    total = float(sum(gaps))     # both scores may move
    print(f"{name:22s} {total:9.5f}  ",
          "holds" if total < 0.8 else "not shown")

report("binary32", relu_float_gap(NET, *box, fmt="binary32"))
report("binary16", relu_float_gap(NET, *box, fmt="binary16"))
report("bfloat16", relu_float_gap(NET, *box, fmt="bfloat16"))
report("bfloat16, sums in 32", relu_float_gap(NET, *box,
       fmt="binary32", products="exact", output="bfloat16"))
report("pruned below 0.1",
       relu_equivalence(NET, prune_layers(NET, "0.1"), *box))
report("weights to 1 decimal",
       relu_equivalence(NET, round_layers(NET, digits=1), *box))
```

```text
binary32                 0.00002   holds
binary16                 0.17455   holds
bfloat16                 1.43775   not shown
bfloat16, sums in 32     0.32275   holds
pruned below 0.1         0.04160   holds
weights to 1 decimal     1.74199   not shown
```

This is the long way, because we wanted the numbers. To *claim* a gap in the short way, write for example
`englib.close_to(monitor, "binary16", by=0.2, flow=(0, 1), vibration=(0, 0.3))`. In place of the format, you can
give another network of the same shape, such as a pruned one. (With a format, `close_to` also rounds the weights to
it, and adds that part of the gap. In the table, the weights are those of `NET`.)

"Not shown" is about the worst case, in which all the rounding errors push in the same direction. At a
typical input the difference is usually much smaller.

### 8-bit integers

Small devices often calculate with integers from −128 to 127. Each real value is replaced by *integer ×
scale*. This is called **quantisation**:

![Real numbers replaced by steps](ml-guide/quantise.svg)

A small scale gives fine steps, but large values are cut off. So the scale of each layer is chosen from the
range of its values. The function `quantise` below does this. Then we calculate the gap of the integer
network, and write a certificate for it:

```python
from englib_cert import quantize_layer, quantized_net_gap_certificate

def quantise(net):
    """Signed 8-bit layers; scales from the range of each layer."""
    layers, scales, scale, zero = [], [], F(1, 255), -128
    for i, (W, b) in enumerate(net):
        low, high = relu_bounds(net[:i + 1], [0, 0], [1, 1], [16, 16])
        last = i == len(net) - 1
        step = max(map(abs, low + high)) / 127 if last \
            else max(high) / 255
        step = F(round(step * 2**20), 2**20)
        out_zero = 0 if last else -128
        layers.append(quantize_layer(W, b, scale, zero, step, out_zero,
                                     relu=not last))
        scales.append(step)
        scale, zero = step, out_zero
    return layers, scales

layers, scales = quantise(NET)
c = quantized_net_gap_certificate(
    layers=layers, output_scales=scales, reference=NET,
    input_scale=F(1, 255), input_min=-128, input_max=127,
    input_low=LOW, input_high=HIGH, rounding="tiesAway",
    splits=[32, 4])
report("int8", map(F, c["gap"]))
ask(c)
```

```text
int8                     0.57641   holds
ACCEPTED bounded
```

For integer networks **with convolutions**, there is a check of its own,
[`quantized-graph-proof`](kinds/quantized-graph-proof.md). It proves claims on the integer outputs, for every
integer input of a
box, and that no 32-bit sum overflows. One detail matters here: after each sum, the software multiplies by a
scale and rounds,
and *every library rounds a little differently*. So the certificate names the rule, such as
`litert-single-rounding-2.18` or
`cmsis-nn-double-rounding-7.0`. On a small network for digits, two of these rules gave different outputs for 15 of 60 images.
The example is `examples/python/integer_cnn.py`.

**Name the rule that your software really uses.** We compared the rules with the programs themselves, on one kind
of processor. Each rule that we could run gave exactly the outputs of its program. But LiteRT does not use its reference rule by default: on numbers
chosen near ties, about one output in ten was different. For the default there is `litert-xnnpack-float32-2.18`. The
page of the check lists what we compared, and where programs differ from the rules.

`quantized-net-gap` also bounds the **gap** to the original for networks with convolutions, for every input of
a box. If the original's margin is larger than the gap, the integer network gives the same class
(`examples/python/integer_cnn_gap.py`). How close is this bound? When each pixel moved by up to 8 of 255 steps, it
was 2 to 3 times the largest gap that we found by searching for networks with one or two convolutions, about 9 to 14 times for
deeper ones, and 43 times for one with a maximum pooling.

All the versions of the pump network together, against the budget of 0.8:

![Gap of each deployment against the proved margin](ml-guide/budget.svg)

What we learn for this network:

- **binary32** costs almost nothing, **binary16** a fifth of the budget, **int8** most of it;
- **bfloat16** alone uses too much. If the sums are kept in binary32, as accelerators do, it fits;
- gaps add up. For a network that is pruned *and* runs in binary16, add the two gaps.

### One certificate for the device

The budget is a good way to think. For a report, one proof that says it all is better. In the short way, tell
`englib.network` **how the network runs**. The claim is then about the scores **as the device calculates them**:

```python
int8 = dict(layers=layers, output_scales=scales,
            input_scale=F(1, 255), input_min=-128, input_max=127,
            rounding="tiesAway")
for name, how in [("binary16", dict(format="binary16")),
                  ("int8", dict(integers=int8)),
                  ("bfloat16", dict(format="bfloat16"))]:
    device = englib.network(NET, **NAMES, **how)
    p = englib.prove(device, lambda y: y.normal >= y.alarm,
                     flow=(0, 1), vibration=(0, 0.3), strict=False)
    print(name, "proved" if p.ok else "not enough margin")
```

```text
binary16 proved
int8 proved
bfloat16 not enough margin
```

With `strict=False`, a claim that is not proved gives a result that is not `ok`, in place of an exception. For bfloat16,
no proof was found, and no input with a false alarm either. The errors *could* add up to more than
the margin. That they do is not shown. A mixture of formats, such as "bfloat16, sums in 32", is possible only in the
long way, with `relu_deployed_certificate`.

Behind this are the checks [`net-graph-deployed`](kinds/net-graph-deployed.md) and
[`relu-deployed`](kinds/relu-deployed.md), which take the gap into account by themselves. In all the
examples with `englib.proved` and `englib.prove` above, the claim was already about the network as it runs in binary64. To leave the
rounding out, you must write it: `arithmetic="real"`.

You can now write in a report: *for every flow, and every vibration up to 3 mm/s, the scores calculated in
half precision, with the sums in any order, never raise an alarm.*

Two more checks give the range of the outputs of the device, without a comparison:
[`relu-float-bounds`](kinds/relu-float-bounds.md) and
[`quantized-net-bounds`](kinds/quantized-net-bounds.md).

## 17 How often is it wrong?

The proofs so far were about the network as a function. They do not say how often its answer is *wrong*. For
that we need data: readings for which we know the right answer, and that were not used for training. We draw
500 of them.

```python
import math, random

def items(seed, n):
    """Invented readings: (flow, vibration, is it an alarm?)."""
    rng = random.Random(seed)
    out = []
    for _ in range(n):
        q, v = rng.random(), rng.random()
        limit = 0.35 + 1.2 * (q - 0.5)**2 + rng.gauss(0, 0.05)
        out.append((q, v, int(v > limit)))
    return out

wrong = [(monitor(q, v).largest == "alarm") != bool(y)
         for q, v, y in items(7, 500)]
print(sum(wrong), "errors in", len(wrong))
rate = englib.error_rate(wrong, confidence=0.95)
print("bound", rate.value)
```

```text
17 errors in 500
bound 0.0506
```

**Read the answer.** The network was wrong 17 times in 500, that is 3.4 %. With other readings it could have
been 15 or 20. So we do not claim 3.4 %. We claim an upper limit, 5.06 %, with a **confidence** of 95 %.
If you need a given limit, write for example
`englib.error_rate(wrong, below=0.05)`. Here this raises `NotProven`, because 17 errors are too many for it.

Englib cannot see where the readings come from. They must be a fair sample of what the monitor will meet, and none
of them may have been used for training. The report says so (`englib.report()`), but only you can check it.

**Where does 5.06 % come from?** Suppose that the true error rate were 5.06 %. How likely would it be to see
at most 17 errors in 500? The answer is 5 %. For any higher rate it is even less likely. So we reject all
rates above 5.06 %:

![Exact binomial tail and the rejected error rates](ml-guide/error-rate.svg)

The curve is the *binomial* distribution, the same as for counting heads in 500 throws of a coin. The
checker calculates it with exact fractions.

**A useful rule.** With no error at all in `n` readings, the limit at 95 % confidence is about `3 / n`. To
show an error rate below 1 in 1000, you need about 3000 readings without any error.

### When there are only a few tests

In engineering, a test may cost weeks. Then 500 readings are out of reach, and statistics say little. Another way
is to use what you know of the **physics**: between two tests, how fast can the value change?

Take a model of the pressure drop of a filter. We want to know how wrong it can be, at any flow from 2 to 10
L/s. We assume that its error changes by at most 0.25 kPa for each L/s. This is the greatest **slope**. Then
each test also says something about the flows around it:

```python
claim = dict(flow=(2, 10), slopes={"flow": 0.25},
             uncertainty=0.2, max_error=1.2)
tests = [dict(flow=4, measured=2.55, predicted=2.93)]
try:
    englib.few_tests(tests, **claim)
except englib.NotProven as e:
    print("make the next test at", e.next_test)
tests.append(dict(flow=10, measured=12.5, predicted=12.6))
print("proved:", englib.few_tests(tests, **claim).ok)
```

```text
make the next test at {'flow': 10.0}
proved: True
```

`slopes` is what we assume, `uncertainty` is that of each measured value, and `max_error` is the claim.

**Read the answer.** With one test, the claim "the model is wrong by at most 1.2 kPa" is not shown, and the program
says where the next test helps most. With the second test, the claim holds at *every* flow of the range:

![Possible errors between two tests, inside the claimed limits](ml-guide/few-tests.svg)

Sometimes you know more: a temperature only rises when the power rises. This is a **trend**. With a trend for each input,
one test at the worst corner is enough for an upper limit, whatever the number of inputs. With slopes only, the
number of tests grows very fast: up to 2 tests with one input, 16 with two and 216 with three, in the example of
the page [`few-tests-validation`](kinds/few-tests-validation.md).

**What you must justify.** The slope or the trend is an assumption about reality. The tests can contradict it,
and then the checker refuses. They can never prove it.

## 18 Knowing when not to answer

Near the limit between *normal* and *alarm*, the network is unsure. It would be better to say so, and to let
a person look.

**Idea.** In place of one answer, give a **set** of answers: {normal}, {alarm}, or both. Choose the sets so
that the true answer is inside with a probability that you fix in advance, such as 95 %. This is called
**conformal prediction** ([arXiv:2107.07511](https://arxiv.org/abs/2107.07511)). It takes three steps:

1. **Turn the scores into probabilities.** The usual function for this is *softmax*. It gives positive
   numbers with the sum 1.
2. **Calibrate.** Take 200 new readings with known answers. For each, note how badly the network did: 1
   minus the probability that it gave to the *true* answer. A value near 0 is good. Sort the 200 values, and
   take the one of rank 191. This is the *threshold*. About 95 % of the values are not above it.
3. **Use it.** For a new reading, keep every answer whose value, 1 minus its probability, is at most the
   threshold.

![Sorted calibration scores and the threshold](ml-guide/conformal.svg)

In code, for a risk of 5 % and for one of 1 %. This is the long way; there is no short one yet:

```python
from englib_cert import (conformal_coverage_certificate,
                         conformal_threshold, prediction_set)

def probabilities(q, v):
    """Softmax of the two scores."""
    n, a = monitor(q, v)
    p = 1 / (1 + math.exp(n - a))
    return 1 - p, p

# Calibration: how badly does the true answer score? (0 is perfect)
scores = [round(1 - probabilities(q, v)[y], 4)
          for q, v, y in items(8, 200)]
new = items(9, 1000)

for risk in (F(1, 20), F(1, 100)):
    q = conformal_threshold(scores, risk)
    sets = [prediction_set([round(1 - p, 4)
                            for p in probabilities(f, v)], q)
            for f, v, _ in new]
    hits = sum(y in s for s, (_, _, y) in zip(sets, new))
    sizes = [sum(len(s) == k for s in sets) for k in (0, 1, 2)]
    print(f"risk {float(risk):.0%}: threshold {float(q):.4f},"
          f" truth in the set {hits / 10:.1f} %,"
          f" sets of 0/1/2 answers: {sizes}")

ask(conformal_coverage_certificate(scores=scores, risk=F(1, 20)))
```

```text
risk 5%: threshold 0.4692, truth in the set 94.6 %, sets of 0/1/2 answers: [12, 988, 0]
risk 1%: threshold 0.7596, truth in the set 99.5 %, sets of 0/1/2 answers: [0, 898, 102]
ACCEPTED covered
```

**Read the answer.** With a risk of 5 %, one answer is almost always enough, and for 12 readings of 1000 no
answer fits. With a risk of 1 % the threshold is higher, so more answers pass. For 102 readings of 1000 both
pass, and the monitor says "ask a person":

![The set of answers against the probability of an alarm](ml-guide/answer-sets.svg)

Nothing was assumed about the quality of the network. A poor network gives many sets with two answers, but
the promise still holds.

**What exactly is promised?** The probability of 95 % is an average, over the calibration readings and the
new ones. In one experiment you may see 94.6 %, as here. It is not a promise for each single reading or for
each class. And it holds only if the new readings are *like* the calibration readings: from the same kind of
pump, in the same conditions.

## 19 Convolutions and larger networks

Networks for images have more than plain layers. The checks with names in `net-graph-…` read a network as a
**graph**: a list of nodes, where each node is one operation that uses the results of earlier nodes.

| Group | Operations |
|---|---|
| weighted sums | `dense` (a plain layer), `sparse`, `conv2d` (convolution), `scale` (batch normalisation after training), `add` |
| with corners | `relu`, `leakyRelu`, `maxpool2d`, `maxpool`, `globalMaxPool` (the largest value of a group) |
| smooth curves | `sigmoid`, `tanh`, `softmax`, `exp`, `sin`, `cos`, `reciprocal` |
| products of two results | `mul`, `square` |

Our example is a small network that sorts images of 6 × 6 pixels into three classes. It has a **residual
connection**, the arrow at the side: a result skips an operation, and is added again later. Most modern
networks use this.

![The small convolutional network as a graph of operations](ml-guide/cnn.svg)

### First with ranges

Networks are often exchanged in files of the ONNX format. We begin with the long way, to see the operations.
`onnx_nodes` reads such a file. Then we take one image, find its class, and ask: **does the class stay the same if every pixel changes by up to 0.02?** The
box is the set of all these changed images. The margin is "score of the best class − score of the second".

```python
from englib_cert import (ENGLIB_HOME, graph_bounds, graph_eval,
                         net_graph_bounds_certificate, onnx_nodes)

net, shape = onnx_nodes(ENGLIB_HOME / "examples/models/small_cnn.onnx")
print(shape, [n["op"] for n in net])

image = [F(int(r == c)) for r in range(6) for c in range(6)]
s = graph_eval(net, image)
best, second = sorted(range(3), key=lambda k: -s[k])[:2]
margin = net + [{"op": "dense", "bias": [0], "weights":
                 [[(k == best) - (k == second) for k in range(3)]]}]
eps = F(1, 50)                       # each pixel may move by 0.02
low = [max(F(0), p - eps) for p in image]
high = [min(F(1), p + eps) for p in image]
print(f"class {best} wins by at least"
      f" {float(graph_bounds(margin, low, high)[0][0]):.3f}")
ask(net_graph_bounds_certificate(nodes=margin, input_low=low,
        input_high=high, output_low=[0]))
```

```text
[1, 6, 6] ['conv2d', 'scale', 'relu', 'conv2d', 'add', 'relu', 'maxpool2d', 'dense']
class 2 wins by at least 0.269
ACCEPTED bounded
```

The margin stays above 0.269, so the second class never wins.

### Then with lines and cases

If each pixel may change by 0.15, ranges are not enough any more. The check
[`net-graph-proof`](kinds/net-graph-proof.md) uses lines and cases, as in sections 7 and 8, now on a graph. This
question is so common that it has a function of its own in the short way:

```python
wide = [[max(F(0), p - F("0.15")) for p in image],
        [min(F(1), p + F("0.15")) for p in image]]
print(f"intervals: margin at least"
      f" {float(graph_bounds(margin, *wide)[0][0]):.2f}")

cnn = englib.network(ENGLIB_HOME / "examples/models/small_cnn.onnx")
same = englib.same_class(cnn, image, 0.15, low=0, high=1)
print("proved: always class", same.value)
try:
    englib.same_class(cnn, image, 0.5, low=0, high=1)
except englib.Disproved as e:
    print("change of 0.5: an image becomes class",
          e.output.index(max(e.output)))
```

```text
intervals: margin at least -0.44
proved: always class 2
change of 0.5: an image becomes class 0
```

The third argument is the greatest change of each pixel, and `low` and `high` keep the brightness between 0 and 1.

With ranges, the lowest margin was −0.44, so nothing was shown. With lines, the claim is proved, here for the
network as it runs in the format of its file, binary32. For a change of 0.5 it is false, and the search returns an image that changes class.

Going back from the output helps especially at residual connections. There, the same value arrives along two
paths. Ranges treat the two paths as independent. Coefficients know that they belong together:

![A residual connection: the same value along two paths](ml-guide/residual.svg)

### And on the device

On another device, the same network may run in half precision. We tell it to `englib.network`, and ask again. The
check behind this is [`net-graph-deployed`](kinds/net-graph-deployed.md):

```python
for fmt in ("binary16", "bfloat16"):
    device = englib.network(cnn, format=fmt)
    try:
        englib.same_class(device, image, 0.12, low=0, high=1)
        print(fmt, "proved")
    except englib.NotProven as e:
        print(fmt, "not proved:", type(e).__name__)
```

```text
binary16 proved
bfloat16 not proved: NotProven
```

In binary16 the claim holds. In the coarser bfloat16, no proof was found, and no counterexample either (that would be
`Disproved`): the rounding errors may be larger than the margin.

**One thing to verify yourself.** The function that reads ONNX files is ordinary Python, and it is not
proved. The certificate is about the nodes that it returns. So compare a few outputs with those of your own
program.

### Products, softmax and attention

A sum of inputs with *fixed* weights is easy to follow with lines. In some networks, two results that both
depend on the input are
**multiplied**. Then a line needs a new rule, which section 27 explains. With it come two important cases:

- **attention**, the building block of transformers: it multiplies results with each other, and applies a
  softmax;
- **formulas of physics**, such as the sine of an angle in a pendulum.

`examples/python/attention_proof.py` trains a small attention block, with 3 items and 6 inputs. Its answer is proved stable when every
number changes by up to 0.1, in exact arithmetic and in binary32. Ranges fail there. This is a small example:
a whole transformer is
still out of reach.

### Which check can read which network

![Which networks can be proved, in which arithmetic](ml-guide/coverage.svg)

In detail:

| Check | Plain ReLU layers | Graphs | Smooth curves | Lines and cases |
|---|---|---|---|---|
| `relu-bounds` | yes | | | |
| `relu-proof`, `vnnlib-proof` | yes | | | yes |
| `net-graph-bounds` | yes | yes | yes | |
| `net-graph-proof`, `net-graph-deployed` | yes | yes | all | yes |
| `net-graph-slopes` | yes | yes | not softmax | |
| `net-graph-float-bounds` | yes | yes | if you state the accuracy of the library | |

### How large

This check calculates two bounds for each neuron that matters. It takes up to 256 of them back through the
network together, in one pass, so it reaches large networks:

| Network, for images of 8 × 8 pixels | Neurons | Weights | Check | Memory |
|---|---|---|---|---|
| plain layers, 6 × 256 | 1,536 | 0.35 million | 3 s | 150 MB |
| convolutions, 16 channels | 3,328 | 0.3 million | 2.4 s | 120 MB |
| plain layers, 6 × 1024 | 6,144 | 5.3 million | 33 s | 0.8 GB |
| convolutions, 64 channels | 13,312 | 4.5 million | 38 s | 0.6 GB |

The times are the work of all processor cores added up. Each row is one certificate for nine claims: the
right class beats each of the nine others. Read the table with care: for the two largest networks, each pixel
moved by 0.02 and 0.04 only, and no neuron had to be split. With larger changes, the number of cases grows quickly.

## 20 Networks too large to prove

The methods above look at every neuron. They do not reach the largest networks. **Randomized smoothing**
([arXiv:1902.02918](https://arxiv.org/abs/1902.02918)) does not look inside the network at all. It only
counts answers, so the network may have any size.

**Idea.**

1. Take one input, and add random noise to it, 100,000 times. The noise is Gaussian, with a standard
   deviation `sigma` that you choose.
2. Let the network classify each noisy copy, and count the answers. Here 99,000 of them were "class A".
3. Define a new classifier: *the answer that comes most often under noise*. For our input, this is class A.
4. Now move the input a little. The noise moves with it, but the two clouds of noisy copies overlap a lot.
   So most copies still get the answer A, and the new classifier does not change its mind.

How far can we move? The worst case is that all the other answers lie on one side, just beyond a line. Then
we can calculate how the share of other answers grows with the distance:

![Noise around an input, and around a shifted input](ml-guide/noise.svg)

As long as less than one half is beyond the line, class A wins. The largest distance for which this is sure
is called the **radius**:

```python
from englib_cert import smoothing_radius_certificate

# 100,000 noisy copies of one input, 99,000 of them given the same class
smooth = smoothing_radius_certificate(samples=100_000, hits=99_000, sigma=F(1, 4),
                                      risk=F(1, 1000))
print("another answer: at most", smooth["bound"], " radius:", smooth["radius"])
ask(smooth)
ask(dict(smooth, radius=0.6))
```

```text
another answer: at most 0.01102  radius: 0.5723
ACCEPTED robust
REFUSED  radius: it needs the class with probability 0.991808, and the bound shows 0.98898
```

**Read the answer.** From the counts, the share of other answers is at most 1.1 %, with a confidence of 99.9
%. This gives a radius of 0.57. **Every** input within that distance keeps the class. A radius of 0.6 would
need a slightly larger count, and is refused. (The distance is the usual, Euclidean one: the square root of
the sum of the squared changes.)

This is weaker than a proof of the network, for three reasons. It holds with a confidence, not for certain.
It is about the new classifier with noise, which you must then really use. And it trusts you that the
samples were drawn as stated. In return, the check takes a hundredth of a second for a network of any size.
Its page is [`smoothing-radius`](kinds/smoothing-radius.md).

## 21 A network that steers a machine

When a network controls a machine, its answer changes the state of the machine, and the new state is its
next input. A small error could grow, step after step. So the question is not only what the network answers,
but **where the machine ends up**.

**The model.** The state `x` holds the numbers that describe the machine, such as an angle and a speed. In
each step, the next state is

> next state = `A x + B (net(x + e) + v) + w`

Here `A x` is what the machine does by itself, `net(…)` is the command of the network, and `B` is the effect
of the command. The letters `e`, `v` and `w` are unknown errors: of the measurement, of the command, and of
the model. Each has a limit, and may be anything within it, at each step.

**Idea.** Find a **region** of states with this property: from every state of the region, the next state is
in the region again. Then the state can never leave it, however many steps there are. If the machine starts
in a larger region, use a chain: each region leads into the next one, and the last one leads into itself.

**Example.** Take a machine with one number as its state. By itself, this number grows by half at each step.
The network is a single tanh, whose command is always between −1 and 1:

```python
from englib_cert import (GraphCounterexample, neural_loop_certificate,
                         neural_loop_regions)

plant = dict(A=[[F(3, 2)]], B=[[1]], disturbance=[F(1, 20)], measurement_error=[F(1, 50)],
             nodes=[{"op": "tanh"}, {"op": "dense", "weights": [[-1]], "bias": [0]}])
regions = neural_loop_regions(start=([-1], [1]), **plant)
print(" → ".join(f"{float(high[0]):.2f}" for _, high in regions))
ask(neural_loop_certificate(regions=regions, **plant))
try:
    neural_loop_certificate(regions=[([-2], [2])], **plant)
except GraphCounterexample as e:
    print("from", round(float(e.input[0]), 2), "the state gets away")
```

```text
1.00 → 0.83 → 0.65 → 0.48 → 0.36 → 0.27 → 0.22 → 0.19 → 0.17 → 0.16 → 0.16
ACCEPTED stays
from -2.0 the state gets away
```

![Each region is sent into the next one](ml-guide/chain.svg)

**Read the answer.** Started anywhere between −1 and 1, the state goes down to ±0.16 and stays there for
ever. The check [`neural-loop`](kinds/neural-loop.md) proves every step of the chain. From 2, however, the
machine grows by 1 in a step, and the command takes back less than 1. So the state gets away.

A larger example is in `examples/python/neural_pendulum.py`: a network with 12 hidden neurons keeps an
inverted pendulum upright. Its state has two numbers, the angle and the speed, so its regions are areas:

![Nested regions of the pendulum with motions inside](ml-guide/loop.svg)

The regions are proved for *every* motion. The simulated motions only show a few of them. Here the model
`A x + B u` is linear. What it leaves out must be covered by the limit on `w`.

### Machines that are not linear, at every instant

Two things are missing above. Real machines are seldom linear: the weight of a pendulum pulls with the *sine* of
the angle. And they do not move in steps: between two readings, the machine goes on moving, while the command
stays the same.

The same check covers both. Give the **speed** of the state as a graph (`plant`), and the time between two
readings (`period`).

**Example.** An arm stands upright in thick oil. Its angle `x`, in radians, changes with the speed `sin(x) + u`:
the weight pulls it further down, and the motor adds `u`. The network reads the angle four times per second.

```python
arm = dict(
    plant=[{"op": "sparse", "rows": [[[0, 1]]], "bias": [0]},   # the angle x
           {"op": "sin"},
           {"op": "sparse", "input": 0, "rows": [[[1, 1]]], "bias": [0]},   # the command u
           {"op": "add", "inputs": [2, 3]}],                    # sin(x) + u
    period=F(1, 4), disturbance=[F(1, 20)], measurement_error=[F(1, 50)])

def motor(strength):
    return [{"op": "tanh"}, {"op": "dense", "weights": [[-strength]], "bias": [0]}]

regions = neural_loop_regions(start=([-1], [1]), nodes=motor(2), **arm)
print("from", float(regions[0][1][0]), "to", round(float(regions[-1][1][0]), 2),
      "in", len(regions), "regions")
ask(neural_loop_certificate(regions=regions, nodes=motor(2), limits=[([1], 1)], **arm))
try:
    neural_loop_certificate(regions=[([-1], [1])], nodes=motor(F(1, 2)), **arm)
except GraphCounterexample as e:
    print("weak motor: from", round(float(e.input[0]), 2), "the arm leaves the region")
```

```text
from 1.0 to 0.11 in 18 regions
ACCEPTED stays
weak motor: from -1.0 the arm leaves the region
```

**Read the answer.** Started within 1 radian, the arm comes back to about 0.1 and stays there. The angle is at most
1 **at every instant**, not only when the network reads it. A motor four times weaker cannot do it, and the search
returns an angle from which the arm leaves.

**How are the instants between two readings covered?** The checker first proves how far the state can move before the
next reading. In that small region it bounds the speed, and how fast the speed changes. From these it bounds the
whole motion, without replacing it by the steps of a simulation.

Two larger examples: `examples/python/neural_pendulum_instant.py` (a pendulum with its real sine, from 1.2 radians
down to 0.06) and `examples/python/neural_vehicle.py` (a vehicle that stays in its lane, with three numbers as its state).
What is not covered: a delay between the reading and the command, and readings that are not evenly spaced. With a
long period or a wide region, the proof may fail although the claim is true.

## 22 Decision trees and boosted ensembles

Most models for tables of measurements are not neural networks. They are sums of many **decision trees**, made
by programs such as
XGBoost and LightGBM. A tree asks one question after another, "is the vibration below 0.35?", and ends at a
**leaf** with a number. The
output of the model is the sum of the numbers of all its trees.

(The word *leaf* has a second meaning here. In section 8 it was a case of a proof. Here it is an end of a
decision tree.)

**Idea.** Take a box of inputs. In each tree, the box can reach only some of the leaves. The others are
excluded, because a question
has the same answer everywhere in the box. So the sum is at most the sum of the *largest reachable* leaf of
each tree:

![The leaves that a box can reach](ml-guide/trees.svg)

If this bound is not good enough, cut the box at one of the thresholds, and do the same in both parts. This is
again the method of
cases of section 8.

Here are the three trees of the drawing, as a small model for our pump. A positive sum means *alarm*. We ask
two things, for a program that adds
in binary32:

```python
from englib_cert import (TreeCounterexample, TreeEnsemble,
                         tree_ensemble_proof_certificate)

# (input, threshold, side of a missing value, below, not below)
trees = [
    (1, 0.35, False, -2, (1, 0.6, False, 1, 2)),
    (0, 0.2, False, -0.5, (0, 0.8, False, 0.5, -0.5)),
    (1, 0.25, False, -0.5, (0, 0.5, False, 0.25, 0.5))]
model = TreeEnsemble(n_inputs=2, trees=[(0, t) for t in trees],
                     base=[0], comparison="<", format="binary32")

ask(tree_ensemble_proof_certificate(
        model, [0, 0], [1, F("0.3")],
        claims=[{"output": 0, "bound": F("-0.9")}]),
    tree_ensemble_proof_certificate(
        model, [0, 0], [1, 1],
        trends=[{"input": 1, "direction": "up"}]))
try:
    tree_ensemble_proof_certificate(
        model, [0, 0], [1, 1],
        trends=[{"input": 0, "direction": "up"}])
except TreeCounterexample:
    print("more flow does not always mean more alarm")
```

```text
ACCEPTED proved
ACCEPTED proved
more flow does not always mean more alarm
```

**Read the answer.** With a vibration of at most 0.3, the sum is at most −0.9, so there is no alarm. The exact
bound is −1, and the rest is room for
rounding. The second certificate proves a trend: more vibration never lowers the sum. For the flow the same
trend is false, and the search finds two
inputs that show it.

**Your own model.** `read_xgboost("model.json")` and `read_lightgbm("model.txt")` read the files that the two
programs save. In our measurements, a
model of 300 trees with 20 inputs, each moving by a quarter of its range, was searched in 3 s and checked in
0.2 s. For very large boxes the bounds get
loose: with 500 trees over the whole range, the bound was true but not useful. The page
[`tree-ensemble-proof`](kinds/tree-ensemble-proof.md) has the details.

## 23 A model in service

All the promises about data need one thing: the new data must be like the old ones. In service, this can
change. A lens gets dirty, a sensor
ages, a new product arrives. Often nobody tells you, and the right answers come late or never. So we watch the
**scores** of the model, for example how
unsure it is, and raise an alarm when they change.

**The difficulty.** If you test again and again, one of the tests will give a false alarm sooner or later,
even when nothing has changed.

**Idea: a bet.** Imagine a player who starts with 1 euro. Before each new score, the player bets on its *rank*
among the scores so far: "it will be among
the high ones". If nothing has changed, every rank is equally likely, so the bets are fair, and nobody can
expect to win. A player who becomes rich
is therefore a sign that something has changed.

This can be made exact: with fair bets, the probability to *ever* own 100 euros is at most 1 %. So we raise
the alarm at 100 euros, and the risk of a false alarm is 1 % **over
the whole life of the monitor**, not at each test.

![The wealth of the player before and after a change](ml-guide/wealth.svg)

In code, with 80 scores from a time when all was well, and a change after 30 new ones:

```python
from englib_cert import shift_monitor_certificate

rng = random.Random(20)
def score(shift=0):              # invented: how unsure the model is
    return F(round(1000 * rng.gauss(0.3 + shift, 0.1)), 1000)

before = [score() for _ in range(80)]
log = ([score() for _ in range(30)]
       + [score(0.15) for _ in range(60)])
c = shift_monitor_certificate(reference=before, scores=log,
                              risk=F(1, 100), ties=range(170))
print("alarm at item", c["alarm"] + 1, "of the log")
ask(c)
```

```text
alarm at item 58 of the log
ACCEPTED ALARM
```

**Read the answer.** The alarm came 28 scores after the change. The verdict is `ALARM`: the certificate is
accepted, because it shows correctly that an alarm was
due. So a program must read the verdict, not only whether the certificate is accepted.

**What is promised, and what is not.** The promise is about *false* alarms. Nothing is promised about how fast
a change is found, or that it is found at all. In our simulations with 1,000
earlier scores, a change by one standard deviation was found after about 20 items, and one by a quarter of it
after about 240. Scores that only spread
out, without moving up or down, were not found.

The checker makes all the bets itself, by a fixed rule. This matters: a list of bets in the certificate could
have been written after the scores were known.

Three more checks belong to the same family:

| Check | It promises |
|---|---|
| [`conformal-alarm`](kinds/conformal-alarm.md) | an alarm on a *single* unusual input, false for at most a chosen share of the normal ones |
| [`conformal-groups`](kinds/conformal-groups.md) | the sets of section 18, with the promise kept in **each group**: each class, or each operating region |
| [`conformal-risk-control`](kinds/conformal-risk-control.md) | an average *loss* below a limit, for example the share of defects that are missed |

Groups matter more than one may think. In one simulation, a region with a tenth of the data was covered 61 %
of the time with one common threshold, and 91 % with its own.
The target was 90 %.

## 24 Choose the right check

Start from your question:

![Questions about the function, and the check that answers each](ml-guide/chooser.svg)

![Questions about the device and the data, and the check that answers each](ml-guide/chooser-2.svg)

All the checks, with links to their pages. A page describes the JSON file and all the options:

| Check | It proves |
|---|---|
| [`relu-bounds`](kinds/relu-bounds.md) | the outputs stay in a box (ranges, cells) |
| [`relu-proof`](kinds/relu-proof.md) | claims on weighted sums of the outputs (lines, cases) |
| [`vnnlib-proof`](kinds/vnnlib-proof.md) | a VNN-LIB file has no counterexample |
| [`net-graph-bounds`](kinds/net-graph-bounds.md) | the outputs of a graph stay in a box |
| [`net-graph-proof`](kinds/net-graph-proof.md) | claims on weighted sums of the outputs of a graph |
| [`net-graph-deployed`](kinds/net-graph-deployed.md) | the same, as calculated with rounding |
| [`net-graph-slopes`](kinds/net-graph-slopes.md) | trends, and limits on the sensitivity |
| [`neural-loop`](kinds/neural-loop.md) | the state of a machine that a network steers stays in regions for ever |
| [`relu-float-bounds`](kinds/relu-float-bounds.md) | the outputs stay in a box, as calculated with rounding |
| [`net-graph-float-bounds`](kinds/net-graph-float-bounds.md) | the same for a graph |
| [`relu-float-gap`](kinds/relu-float-gap.md) | the gap between the network with rounding and the exact one |
| [`quantized-net-bounds`](kinds/quantized-net-bounds.md) | the outputs of an integer network stay in a box, without overflow |
| [`quantized-net-gap`](kinds/quantized-net-gap.md) | the gap between an integer network and the original |
| [`relu-deployed`](kinds/relu-deployed.md) | claims on the network as it runs, with rounding or in integers |
| [`relu-equivalence`](kinds/relu-equivalence.md) | the gap between two networks of the same shape |
| [`error-rate-bound`](kinds/error-rate-bound.md) | an upper limit of an error rate, with a confidence |
| [`conformal-coverage`](kinds/conformal-coverage.md) | how often a set of answers contains the truth |
| [`smoothing-radius`](kinds/smoothing-radius.md) | a radius for a classifier of any size, with a confidence |
| [`onnx-vnnlib-proof`](kinds/onnx-vnnlib-proof.md) | a property file holds for network files, both read by the checker |
| [`quantized-graph-proof`](kinds/quantized-graph-proof.md) | claims on an integer network with convolutions, by the rounding rule of the software |
| [`tree-ensemble-proof`](kinds/tree-ensemble-proof.md) | claims and trends of decision trees, forests and boosted ensembles |
| [`conformal-shift-monitor`](kinds/conformal-shift-monitor.md) | an alarm when the data change, ever false with a small probability |
| [`conformal-alarm`](kinds/conformal-alarm.md) | an alarm on a single unusual input |
| [`conformal-groups`](kinds/conformal-groups.md) | sets of answers, with the promise kept in each group |
| [`conformal-risk-control`](kinds/conformal-risk-control.md) | an average loss below a limit |

The Python function of a check has the same name, with underscores and `_certificate` at the end:
`relu_bounds_certificate` for `relu-bounds`. You can also write the JSON file from any other language. The
[format](certificate-format.md) is public.

Two general checks are useful for models too: [`area-metric`](kinds/area-metric.md) compares predictions
with measurements, and [`error-accumulation`](kinds/error-accumulation.md) limits errors that are carried
through a loop.

**In a project**, the certificates follow the model:

![Certificates in a project](ml-guide/workflow.svg)

**The short way does this for you.** `englib.proved` stores each proof beside your program, in `englib_proofs`:
one file that says what was proved, and its certificate. Commit them. The environment variable `ENGLIB_MODE` says
what happens where the program runs:

| Where | `ENGLIB_MODE` | What happens at the first call |
|---|---|---|
| on your machine | `auto` (or not set) | the stored proof is used if network, claim and ranges are the same; otherwise a new one is searched |
| in continuous integration | `check` | nothing is searched; the checker verifies the stored certificate again |
| in service | `stored` | nothing is searched, and the checker is not needed; the stored file is trusted |

In the last two, a proof that is missing or no longer fits the network raises `StaleProof`. So if somebody trains the
network again and forgets the proof, the tests that call the function fail. The command `englib check .` does this for all the functions of a
project, without any test, and `pytest --englib` makes a test of each one ([daily usage](daily-usage.md)). The page
[stored proofs](stored-proofs.md) describes the files, also for other languages.

**With certificates of any kind**, keep them next to the model, and let your continuous integration check them at
each change. `englib.require(certificate)` raises an exception unless the checker accepts it.
`check(certificates, report=True)` returns a report with the version of Englib, the name of the
Lean theorem, and a fingerprint (SHA-256) of each certificate, so that you can show later exactly what was
checked.

---

# D. The theory in detail

Part B used one small network. This part gives the general form of each method, says why it is right, and
what it costs. Each section starts from what you know from part B.

## 25 Notation

| We write | For |
|---|---|
| `x` | the list of inputs of a layer, `x₁, x₂, …` |
| `W`, `b` | the weights and the biases of a layer |
| `z = W x + b` | the sums of the layer: `zᵢ = Wᵢ₁ x₁ + Wᵢ₂ x₂ + … + bᵢ` |
| `a = max(0, z)` | the results after ReLU, the inputs of the next layer |
| `y` | the outputs of the network |
| `c · y` | a weighted sum of the outputs, `c₁ y₁ + c₂ y₂ + …` |
| `[l, u]` | a range, from the lowest value `l` to the highest value `u` |
| `Σ` | "the sum of all" |

The last layer has no ReLU. In Lean, the whole network is these few lines. They say: with no layer, the
output is the input; with one layer `L`, calculate its sums; with more layers, calculate the sums, apply
ReLU, and go on with the rest `Ls`:

<!-- from Englib/Core/NeuralNet/Defs.lean -->
```lean
/-- The output of the network: affine layers with `relu` between them, none after the last. -/
def eval : List Layer → List Rat → List Rat
  | [], x => x
  | [L], x => affine L x
  | L :: Ls, x => eval Ls (relu (affine L x))
```

**Why fractions?** `Rat` is Lean's type of fractions. Sums, products and comparisons of fractions are exact.
Every number stored in a computer is a fraction. So the network of the theorem is exactly the network of the
file. The functions `sigmoid`, `tanh` and `softmax` do not give fractions. For them the theorems speak about
real numbers, and the proved ranges are still fractions.

**A box**, in Lean `InBox l u x`, says that `lᵢ ≤ xᵢ ≤ uᵢ` for each input. Most claims have the form:

> for every `x` in the box, *something* holds for the output at `x`.

## 26 Ranges in general

**The rule for a sum.** Let each input `xᵢ` be in `[lᵢ, uᵢ]`. The sum `w₁ x₁ + w₂ x₂ + …` is lowest when
each term is lowest. A term with a positive weight is lowest at `lᵢ`, and one with a negative weight at
`uᵢ`. For the highest value, take the other ends.

*Example*: `2 x₁ − 3 x₂`, with both inputs in `[0, 1]`. Lowest: `2·0 − 3·1 = −3`. Highest: `2·1 − 3·0 = 2`.

**The rule for ReLU.** It never decreases when `z` increases. So `[l, u]` becomes `[max(0, l), max(0, u)]`.

**Why the method is right.** Each rule takes ranges that hold the inputs of an operation, and gives a range
that holds its result. We apply it layer after layer. So the last range holds the output. In mathematics
this step-by-step argument is called *induction*. The theorem is `NeuralNet.eval_mem_bounds`.

**How much is lost.** With cells of width `h`, the loss is at most a constant times `h`. So it goes to 0 as
the cells get smaller. For the tiny network, `k × k` cells give the bound `2 + 2/k`. But the constant grows
with the number of layers, and the number of cells grows very fast with the number of inputs.

**When nothing is lost.** If raising an input can only raise the output, for each input (or only lower it),
then the extreme values are at a corner of the box, and ranges find them exactly.

## 27 Lines in general

### One ReLU

For a neuron with the range `[l, u]` there are three cases:

![The three cases of a ReLU](ml-guide/triangle.svg)

If `u ≤ 0`, the neuron is **off** and its result is 0. If `l ≥ 0`, it is **on** and its result is `z`. In
both cases nothing is lost. If `l < 0 < u`, the sign is unknown, and the neuron is called **unstable**. Then
the true points (the thick blue line) are replaced by the smallest region with straight sides that holds
them, a triangle. This is called the *triangle relaxation*. A **relaxation** is an easier problem that
allows more than the true one. So its bound is safe.

### Going back through a layer

When we go back from the output, each `a` arrives with a coefficient `A`. We need a lower or an upper line
for the product `A · max(0, z)`. One simple fact is enough for both. For **any** slope `d`:

> `A · max(0, z) ≥ d · z + k`, where `k` is the smallest value of `A · max(0, z) − d · z` at the three points `z = l`, `z = u` and `z = 0`.

*Why?* The difference `A · max(0, z) − d · z` consists of two straight pieces, joined at 0. Such a function
is smallest at an end or at the corner.

*Example*: `A = −1`, the range `[−2, 2]`, and the slope `d = −1/2`. At the three points the difference is
−1, −1 and 0. So `k = −1`, and `−max(0, z) ≥ −z/2 − 1`. This is the line `a ≤ (z + 2)/2` of section 7, with
the signs changed.

The whole method, for the claim `c · y ≤ d₀`:

1. Start with the expression `d₀ − c · y`. We want to show that it is at least 0.
2. Replace each ReLU of the last hidden layer by its line. Now only the sums `z` of that layer are left.
3. Put `W x + b` in place of `z`. Now only the results of the layer before are left.
4. Repeat until only the inputs are left. Then take the lowest value over the box, by the rule for a sum.

A bad slope gives a weak bound, but still a true one. That is why the slopes may come from a program that we
do not trust. This method is known as CROWN ([arXiv:1811.00866](https://arxiv.org/abs/1811.00866)). With the
splits it is known as β-CROWN ([arXiv:2103.06624](https://arxiv.org/abs/2103.06624)). In Englib, the checker
does each step with exact fractions.

### Better ranges first

The lines depend on the range `[l, u]` of each neuron: a narrow range gives a small triangle. So the checker
first uses the same method to calculate a better range for each neuron, layer by layer, and only then the
bound of the output. This matters more than anything else. In one example of section 29, it reduced the
proof from 957 leaves to 5.

### Graphs

In a graph, a result may be used at several places. Each of them sends back a coefficient, and we add them
up. So `x − x` gives the coefficient 0, as we saw in section 19. There are lines for the other operations
too:

- **The largest of several values.** For any slopes `dⱼ`, `A · max(x) ≥ Σ dⱼ xⱼ + k`. Here `k` is the
  smallest value that is possible, over the choice of which `xⱼ` is the largest.
- **`tanh` and `sigmoid`.** These curves bend one way on the left of 0, and the other way on the right. A
  tangent, or a line through the end points, stays on one side of the curve, and this is what the theorem
  checks. Two parallel lines hold the curve much better than a range:

![The two lines that hold tanh between −1 and 1](ml-guide/tanh-lines.svg)

- **A product of two results.** For any slopes `d` and `e`, `A · x · y ≥ d x + e y + k` on a box of `x` and
  `y`. Here `k` is the smallest value of
  `A x y − d x − e y` at the four corners. *Why?* With `y` fixed, the difference is a straight line in `x`, so
  it is smallest at an end. The same holds for `y`.
  A split cuts the range of `x` or `y` in two.
- **The softmax** compares every entry with every other one through exponentials. Lines for these exponentials
  give a plane for each entry.

The theorems are `reluConst_le` for the ReLU, `maxConst_le` for the maximum, `mulConst_le` for a product,
`SmoothLine.sigConst_le` for the smooth
curves, `SoftmaxLine.plane_le` for the softmax, and `GraphProof.goBack_le` for the whole way back.

## 28 The other evidence: multipliers

Sometimes the claim holds with nothing to spare, or the inputs satisfy extra conditions. Then the search may
use a second kind of evidence.

**Idea.** In a leaf we know some facts, such as "`1 − x₁` is at least 0". If a sum of known facts, each
multiplied by a suitable number, gives the claim, then the claim is proved. These numbers are called
**Farkas multipliers**, after a theorem which says that for linear facts such multipliers always exist.

*Example*, leaf 3 of the tiny network. Both neurons are on. We want `2 − y ≥ 0`. We know:

| Fact | Multiplied by | Adds to the sum |
|---|---|---|
| `y = a₁ + a₂`, so `a₁ + a₂ − y = 0` | 1 | `a₁ + a₂ − y` |
| `a₁ = z₁`, so `z₁ − a₁ = 0` | 1 | `z₁ − a₁` |
| `a₂ = z₂`, so `z₂ − a₂ = 0` | 1 | `z₂ − a₂` |
| `z₁ = x₁ + x₂`, so `x₁ + x₂ − z₁ = 0` | 1 | `x₁ + x₂ − z₁` |
| `z₂ = x₁ − x₂`, so `x₁ − x₂ − z₂ = 0` | 1 | `x₁ − x₂ − z₂` |
| `x₁ ≤ 1`, so `1 − x₁ ≥ 0` | 2 | `2 − 2 x₁` |

Add up the last column. Almost everything cancels, and `2 − y` is left. All the facts are at least 0, so `2
− y ≥ 0`. Done.

**The rule for the signs.** A fact "= 0" may have any multiplier. A fact "≥ 0" needs a multiplier that is
not negative. The facts that the checker knows are the sums of each layer, the three sides of the triangle,
`a = z` or `a = 0` when the sign is known, the box, and the extra conditions on the inputs.

**The checker does not ask where the multipliers come from.** It calculates the sum. If the result does not
show the claim, the leaf is refused. So a solver that rounds can still lead to an exact proof.

Three details, for those who look into a certificate:

- a **lemma** proves a better range for one neuron, and all the leaves below it may use it;
- a split may also cut the range of an input, or of any neuron at any value;
- some cases contain no input at all, for example "`z₁ ≥ 0` and `z₁ ≤ −1`". There the multipliers show that
  the facts contradict each other.

One tree may use lines in some leaves and multipliers in others.

## 29 What can always be proved, and at what cost

Two words are common in this field:

- **sound**: what is accepted is true. For Englib's checker, this is proved in Lean.
- **complete**: everything true can be shown.

**Is there always a proof?** Yes, for a claim `c · y ≤ d₀` on a box and a network with ReLU: split *every*
neuron. In each case the network is one linear formula, and there the multipliers always exist. (This
argument is standard mathematics. We have not formalised it in Lean.)

**Is it always found?** No. With `n` unstable neurons there may be `2ⁿ` cases. The problem is known to be
hard in general, even for very simple networks: it is *NP-complete*
([arXiv:2108.13179](https://arxiv.org/abs/2108.13179)). The search stops at a limit that you can set,
`max_leaves`, and says so.

### Measurements

These are trained networks, checked with an earlier version of `relu-proof`. Since then the check of the larger ones
has become much faster: up to 40 times for 6 × 256. For still larger networks, see the times in section 19. "5 inputs, 2 × 50" means two hidden layers of 50 neurons. The *radius* is how
far each input may move, on a scale where the inputs go from 0 to 1. The larger networks were measured on a
shared computer, so read the times as orders of magnitude.

| Network | Radius | Leaves | Search | Check | Size of the evidence |
|---|---|---|---|---|---|
| pump, 2 inputs, 2 × 4 | whole box | 4 | 0.1 s | 0.01 s | 0.3 kB |
| 5 inputs, 2 × 50 | 0.03 | 4 | 0.1 s | 0.1 s | 0.2 kB |
| 5 inputs, 2 × 50 | 0.08 | 44 | 1 s | 0.2 s | 9 kB |
| 5 inputs, 4 × 50 | 0.03 | 5 | 0.3 s | 0.3 s | 0.6 kB |
| digits (64 inputs), 4 × 50 | 0.05 | 9 | 1.3 s | 0.6 s | 0.6 kB |
| digits, 4 × 50 | 0.12 | 2502 | 21 s | 9 s | 1.1 MB |
| digits, 4 × 200 | 0.05 | 9 | 3 s | 3 s | 0.6 kB |
| digits, 6 × 256 | 0.03 | 9 | 8 s | 12 s | 0.6 kB |
| digits, residual convolutions, 1,792 neurons (`net-graph-proof`, first version) | 0.05 | 1 | 4 s | 9 s | 0.1 kB |

For the digits, one property is nine claims: the right class beats each of the nine others. With one proof for
each claim, 9 leaves mean that no neuron had to be split. For the convolutions, one proof covers the nine
claims in a single leaf.

![Time to search and to check, by network](ml-guide/effort.svg)

What the measurements show:

- **The radius decides.** On the same network, a radius of 0.12 in place of 0.05 raised the leaves from 9 to
  2502.
- **The width and the depth decide the cost of a check.** The checker goes back through the network for
  each unstable neuron, today for up to 256 of them together. For plain layers this grows with the cube of the width and the square of the depth.
  In convolutions each neuron reads few others, so it is cheaper.
- **Lines are worth the effort.** On the residual network, ranges prove none of eight images at any radius
  that we tried. Lines prove seven at the radius 0.05. The eighth claim is false, and the search returns the
  changed image.
- **Better ranges beat more splits.** An earlier version used multipliers only. For "5 inputs, 4 × 50" it
  needed 957 leaves and 375 s, in place of 5 leaves and 0.3 s.

**Networks can be trained to be easy to prove.** We trained the 6 × 256 network again, with ranges included
in the training loss. Fewer neurons were then unstable, and the check took 3 s in place of 12. Trained in
this way, a network of 3 × 1024 neurons needed about 37 s of search and 14 to 20 s of check for each of nine
properties.

**What rounding costs.** We tried 120 properties of five convolutional networks, for the scores as
calculated in several formats. 10 of the properties are false. For the others:

| Arithmetic | Proved | No proof found |
|---|---|---|
| exact, or binary32 | 110 | 0 |
| sums in binary32, results stored in binary16 | 109 | 1 |
| sums in binary32, results stored in bfloat16 | 102 | 8 |
| everything in binary16 | 30 | 82 |

In the last row, each neuron adds up to hundreds of terms in low precision. In the worst case, the errors
are larger than the margin.

## 30 Slopes

Section 15 used the slope of the output. ReLU has a corner, where the derivative does not exist. So we use
the slope between *two points* instead, the slope of a **chord**:

![The slope of a chord, for a ReLU](ml-guide/chord.svg)

Take two inputs `x` and `y` of the box. The change of an output can be written as

> `f(y) − f(x) = s₁ (y₁ − x₁) + s₂ (y₂ − x₂) + …`

with a slope `sⱼ` for each input. The checker calculates a range for each slope, by the rules of this table:

| Operation | What happens to the range of the slope |
|---|---|
| weighted sum | combined by the sign of each weight, as in section 26 |
| ReLU | times 1 if the neuron is on, times 0 if it is off, otherwise times `[0, 1]` |
| sigmoid, tanh | times `[0, 1/4]`, times `[0, 1]` |
| sum of two nodes | added |
| maximum | the lowest and the highest of the group |

Two results follow:

- **Trend**: if the range of `sⱼ` is not below 0, the output never falls when input `j` rises. If it is not
  above 0, the output never rises.
- **Sensitivity**: the output changes by at most `L₁ |y₁ − x₁| + L₂ |y₂ − x₂| + …`, where `Lⱼ` is the
  largest size of `sⱼ`.

## 31 Rounding

### One operation

A device calculates an operation, and rounds the exact result `r` to a number `r'` that it can store. We
only use this fact:

> `|r' − r| ≤ u · |r| + η`, if `|r|` is not larger than the largest number of the format.

Here `u` is the relative error of the format, and `η` is a tiny number for results close to 0. In Lean:

<!-- from Englib/Core/Float/Error.lean -->
```lean
def Rounds (F : Fmt) (x y : ℚ) : Prop := |x| ≤ F.max → |y - x| ≤ F.u * |x| + F.eta
```

| Format | Relative error `u` | Largest number |
|---|---|---|
| binary32 | 2⁻²⁴ ≈ 6 × 10⁻⁸ | about 3 × 10³⁸ |
| binary16 | 2⁻¹¹ ≈ 5 × 10⁻⁴ | 65506 |
| bfloat16 | 2⁻⁸ ≈ 4 × 10⁻³ | about 3 × 10³⁸ |
| E4M3, an 8-bit format | 2⁻⁴ ≈ 6 × 10⁻² | 450 |

That rounding to the nearest number satisfies this inequality is itself a theorem (`Float.rounds_roundRaw`).

### A sum of many terms

With rounding, the result of a sum depends on the *order* of the additions. Libraries choose the order
themselves: in blocks, or on several cores. So Englib assumes no order. Its bound holds for **every** order
and every grouping. For `k` terms `t₁, …, t_k`, the error is at most

> `((1 + u)^(k−1) − 1) · Σ |tᵢ|`, plus a small term with `η`.

### Through the layers

Let `eᵢ` be the gap of input `i` of a layer. At the output of a neuron with the weights `w`, the gap is at
most

> (rounding error of this sum) + `Σ |wᵢ| · eᵢ`.

ReLU never makes a gap larger. So we calculate the gap layer after layer, like a range. The factor `Σ |wᵢ|`
explains why the gap grows with the depth.

### From the gap to the claim

Let `Gₖ` be the gap of output `k`. The weighted sum `c · y` on the device differs from the exact one by at
most `Σ |cₖ| Gₖ`. So, to claim `c · y ≤ d₀` for the device, it is enough to prove a stricter claim for the
exact network:

> `c · y ≤ d₀ − Σ |cₖ| Gₖ`.

This is the budget of section 16, as a formula. The theorem is `NeuralNet.Deployed.claims_of_near`.

### A finer calculation for graphs

The gap at the output treats all errors alike. The check `net-graph-deployed` does better. When it goes back
through the graph, the result of node `j` arrives with a coefficient `Aⱼ`. If the rounding error of this
node is at most `Eⱼ`, it changes the claim by at most `|Aⱼ| · Eⱼ`. All the errors together cost

> `Σ |Aⱼ| Eⱼ`.

So an error counts only as much as it matters for *this* claim. If the coefficient cancels, the error costs
nothing.

### Library functions

No standard says how accurate `exp` or `tanh` must be in a library. So you must state the accuracy in the
certificate, and the report repeats it as an assumption.

## 32 Integers and changed networks

### Integers

A neuron with 8-bit integers calculates

> `q = clamp(z_out + round(m · (b + Σ wⱼ (qⱼ − z_in))))`.

In words: subtract the zero point `z_in` of the inputs, add up in a large integer, multiply by a scale
factor `m`, round to an integer, add the zero point `z_out`, and cut the result to the range from −128 to
127 (`clamp`). A *zero point* is the integer that stands for 0.

Everything here is an integer or an exact fraction. So ranges can be calculated exactly, step by step. The
checker also shows that the large integer never overflows its 32 bits, in any order of the sum.

The gap to the original network has four sources in each layer: the weights were rounded, the inputs already
have a gap, the result is rounded, and large values are cut.

**What to verify yourself**: that your software uses this formula. Some programs round twice. Then the bound
does not apply as it is.

### Two networks of the same shape

A pruned network has other weights than the original one. Let a neuron have the weights `w` and the inputs
`x` in the first network, and `w'` and `x'` in the second. Then

> `w' · x' − w · x = (w' − w) · x + w' · (x' − x)`.

The first part comes from the change of the weights, the second from the gap of the inputs. Again, the gap
is calculated layer after layer.

## 33 Statistics

### The error rate

Let `p` be the true, unknown error rate, and `k` the number of errors that we saw in `n` readings. The
readings must be independent. Let `P(p)` be the probability to see *at most* `k` errors if the rate is `p`.
The checker does two things:

1. it calculates `P` at the claimed limit, as an exact fraction, and verifies that it is not above the risk,
   for example 5 %;
2. it uses the theorem that `P(p)` falls when `p` rises (`Statistics.binomial_Iic_antitone`). So every
   higher rate is rejected too.

The smallest limit that passes is called the *Clopper–Pearson* bound. It uses no approximation, so it also
holds for a small `n`.

### Conformal prediction

The proof is a counting argument. We have the values of `n` calibration readings, and the value of one new
reading, `n + 1` numbers in all.

1. Suppose that the readings are **exchangeable**: every order of them is equally likely. This is true, for
   example, when they are drawn independently from the same source.
2. Then the new value is equally likely to have any rank among the `n + 1` numbers. So it is among the `k`
   smallest with a probability of at least `k / (n + 1)`.
3. If it is among them, it is not above the calibration value of rank `k`, the threshold. Then the true
   answer is in the set.
4. We want a probability of at least `1 − risk`. So we choose `k` as `(n + 1)(1 − risk)`, rounded up.

For 200 readings and a risk of 5 %, `201 × 0.95 = 190.95`, so `k = 191`. This is the rank that we used in
section 18. The theorem is `Statistics.exchangeable_coverage`.

### Randomized smoothing

Let `p` be the probability of class A under noise. The checker first finds a lower limit of `p` from the
counts, as for the error rate.

Now move the input by a distance `R`. Which arrangement of the other classes is the worst? The answer is the
drawing of section 20: all of them on one side, beyond a straight line across the direction of the move.
This is the *Neyman–Pearson lemma*. In this worst case, class A keeps more than one half as long as

> `p > Φ(R / sigma)`

where `Φ` is the distribution function of the normal distribution: `Φ(t)` is the probability that a standard
normal number is at most `t`. In the example, `sigma = 0.25` and `p ≥ 0.98898`. This gives `R = 0.5723`.

The theorem is `Smoothing.stdGaussian_shift_ge`. It holds for any classifier and any number of inputs.

---

# E. The proofs in Lean

## 34 Reading Lean

You do not need Lean to use the checks. You need a little of it to read what they promise. This section
teaches that much.

### The vocabulary

| You see | It means |
|---|---|
| `x : ℚ` | `x` is a fraction. `ℚ` and `Rat` are the same type |
| `List ℚ` | a list of fractions |
| `structure Layer where …` | a record with named fields |
| `inductive PTree where …` | a type with several forms, here a tree: a leaf or a split |
| `def f (x : A) : B := …` | a function that takes an `A` and gives a `B` |
| `\| [] => …`, `\| L :: Ls => …` | two cases: the empty list, and "a first element `L`, then the rest `Ls`" |
| `theorem name (h : P) : Q := …` | if `P` holds, then `Q` holds. After `:=` comes the proof |
| `{x : List ℚ}` | an argument that Lean finds by itself |
| `∀`, `∃`, `¬`, `∧`, `∨`, `→` | for all, there is, not, and, or, implies |
| `P.1`, `P.2` | the first and the second part of a pair |
| `by …` | a proof written as a list of steps |
| `#guard e` | a test: the build fails if `e` is not `true` |

### Two kinds of "true"

This is the most important idea. Lean has two different things:

- a **`Bool`** is a *calculated answer*, `true` or `false`. The checker is a function that gives a `Bool`;
- a **`Prop`** is a *mathematical sentence*. It is not calculated. It must be proved.

A **soundness theorem** connects the two. This is the one for proof trees:

<!-- from Englib/Core/NeuralNet/Farkas.lean -->
```lean
theorem sound {t : PTree} (h : check (prep Q) t = true) {x : List ℚ}
    (hx : InBox Q.lo Q.hi x) : dot Q.c (eval Q.net x) ≤ Q.d
```

Read it piece by piece:

- `h : check (prep Q) t = true`: suppose that the checker, for the question `Q` and the tree `t`, calculated
  `true`;
- `hx : InBox Q.lo Q.hi x`: and let `x` be an input in the box of `Q`;
- `dot Q.c (eval Q.net x) ≤ Q.d`: then `c · y ≤ d` holds for the output `y` of the network at `x`.

This is the sentence "if the checker accepts, the claim is true", in Lean.

### A definition

This is the box. Three lists are read in parallel: the lowest values, the highest values, and the inputs.
The last line refuses lists of different lengths:

<!-- from Englib/Core/NeuralNet/Defs.lean -->
```lean
/-- `x` lies in the box `[l, u]`: same lengths and `l ≤ x ≤ u` componentwise. -/
def InBox : List Rat → List Rat → List Rat → Prop
  | [], [], [] => True
  | l :: ls, u :: us, x :: xs => l ≤ x ∧ x ≤ u ∧ InBox ls us xs
  | _, _, _ => False
```

### A proof

This is the theorem behind section 6, "the proved range holds the output", in five lines:

<!-- from Englib/Core/NeuralNet.lean -->
```lean
/-- **Every input in the box gives an output in the propagated box.** -/
theorem eval_mem_bounds : ∀ (net : List Layer) {l u x : List ℚ}, InBox l u x →
    InBox (bounds net l u).1 (bounds net l u).2 (eval net x)
  | [], _, _, _, h => h
  | [L], _, _, _, h => affine_mem L h
  | L :: L' :: Ls, _, _, _, h => eval_mem_bounds (L' :: Ls) (relu_mem (affine_mem L h))
```

It is the argument of section 26, "layer after layer":

- no layer: the output is the input, so the assumption `h` is already the answer;
- one layer: use the fact `affine_mem`, the rule for sums;
- more layers: use `affine_mem`, then `relu_mem`, the rule for ReLU, and then the theorem itself for the
  remaining layers.

### A proof with steps

One level deeper, the rule for a sum is proved with *tactics*. Each line is one step:

<!-- from Englib/Core/NeuralNet.lean -->
```lean
    obtain ⟨ih1, ih2⟩ := dot_mem ws ls us xs h
    have hdot : dot (w :: ws) (x :: xs) = w * x + dot ws xs := by simp [dot]
    simp only [dotLo, dotHi, hdot]
    split_ifs with hw
    · constructor <;> nlinarith
    · constructor <;> nlinarith
```

| Step | What it does |
|---|---|
| `obtain ⟨a, b⟩ := …` | takes an "and" apart, and names the two parts |
| `have h : P := …` | proves a small fact, for use below |
| `simp only [f]` | replaces a name by its definition |
| `split_ifs with hw` | looks at two cases: the weight is not negative, or it is |
| `constructor <;> t` | proves both parts of an "and" with `t` |
| `nlinarith` | finishes a proof of inequalities by itself |

### Two details of the library

- **Two files for each check.** `Defs.lean` holds what the checker runs. The file next to it holds the
  theorems. So the program stays small.
- **Data that carry their proof.** The checker returns a record such as `VerifiedReluBounds`. One of its
  fields is a *proof* that the check passed. Without this proof, Lean does not let anybody build the record.

## 35 One theorem from end to end

Here is the tiny network of part B once more, now in Lean, with nothing left out. The file is
[`Tests/MLGuide.lean`](../Tests/MLGuide.lean), and the project's tests check it.

**Step 1: the network.** Two layers, each with its weights and biases. The two `#guard` lines repeat what we
did by hand in sections 5 and 6:

```lean
/-- y = max(0, x₁ + x₂) + max(0, x₁ − x₂). -/
def toy : List Layer :=
  [⟨[[1, 1], [1, -1]], [0, 0]⟩,   -- z₁ = x₁ + x₂ and z₂ = x₁ − x₂, then ReLU
   ⟨[[1, 1]], [0]⟩]               -- y = a₁ + a₂

#guard eval toy [1, 1 / 2] = [2]                    -- run the network at one input
#guard bounds toy [-1, -1] [1, 1] = ([0], [4])      -- interval propagation over the box
```

**Step 2: the first method.** We claim `0 ≤ y ≤ 4`. The proof uses the theorem `eval_mem_bounds` of the last
section. The words `decide +kernel` ask Lean to calculate that the proved range fits in the claimed one:

```lean
/-- Every input of the box gives an output between 0 and 4. -/
theorem toy_le_four {x : List ℚ} (hx : InBox [-1, -1] [1, 1] x) :
    InBox [0] [4] (eval toy x) :=
  InBox.mono (by decide +kernel) (eval_mem_bounds toy hx)
```

**Step 3: the third method.** We write the claim `y ≤ 2`, and the tree of section 8. The splits are on `(1,
0)`, which is `z₁`, and on `(1, 1)`, which is `z₂`. Each leaf holds multipliers, as in section 28. An entry
`(kind, layer, neuron, m)` names one fact and its multiplier `m`. (The multipliers are −1 here, because the
checker subtracts the facts instead of adding them.)

```lean
/-- The claim: y ≤ 2 on the box [−1, 1]². -/
def claim : Farkas.Query := { net := toy, lo := [-1, -1], hi := [1, 1], c := [1], d := 2 }

/-- The proof: split on the sign of z₁, then on that of z₂. -/
def tree : Farkas.PTree :=
  .split (1, 0) 0
    (.leaf [(0, 1, 0, -1)])                 -- z₁ ≤ 0: y = a₂ ≤ 2
    (.split (1, 1) 0
      (.leaf [(0, 1, 0, -1)])               -- z₂ ≤ 0: y = a₁ ≤ 2
      (.leaf [(0, 1, 0, -1), (3, 0, 0, -1), (3, 0, 1, -1),
        (0, 0, 0, -1), (0, 0, 1, -1)]))     -- both active: y = 2 x₁ ≤ 2

#guard Farkas.check (Farkas.prep claim) tree        -- the checker accepts the proof
#guard !Farkas.check (Farkas.prep { claim with d := 19 / 10 }) tree   -- y ≤ 1.9 is false
```

The last `#guard` is a test in the other direction: for the false claim `y ≤ 1.9`, the same tree is refused.

**Step 4: the theorem.** First, Lean calculates that the checker says `true`. Then the soundness theorem
turns this into the claim:

```lean
/-- The proof tree passes, recomputed by Lean's kernel. -/
theorem tree_ok : Farkas.check (Farkas.prep claim) tree = true := by
  rw [Farkas.check, Par.all_eq]   -- the parallel loop is the plain one (a proved lemma)
  cbv                             -- compute both sides, with a proof

/-- **Every input of the box gives an output of at most 2.** -/
theorem toy_le_two {x : List ℚ} (hx : InBox [-1, -1] [1, 1] x) :
    dot [1] (eval toy x) ≤ 2 :=
  Farkas.sound tree_ok hx
```

The command `#print axioms toy_le_two` lists everything that the theorem rests on. The answer is `propext`,
`Classical.choice` and `Quot.sound`, the three standard axioms of Lean, and nothing else.

**Two levels of trust.** The same check can be done in two ways:

| | Everyday: the program `englib-check` | Strictest: inside Lean, as above |
|---|---|---|
| Who calculates | the compiled program | the *kernel*, the small core of Lean that verifies every proof |
| What you trust besides | Lean's compiler, and the part that reads the JSON file | nothing |
| Time for the pump, 4 leaves | about 0.01 s | about 20 s |
| Good for | daily work, large proofs | a small claim of great importance |

## 36 Map of the theorems

All names start with `Englib.`, which we leave out. The first theorem speaks about an accepted certificate.
The second holds the mathematics behind it.

| Check | About an accepted certificate | The mathematics |
|---|---|---|
| `relu-bounds` | `Cert.VerifiedReluBounds.mem` | `NeuralNet.eval_mem_bounds`, `eval_mem_of_cells` |
| `relu-proof` | `Cert.VerifiedReluProof.holds`, `holds_any`, `unsafe_empty` | `NeuralNet.Farkas.sound_all`, `sound_any`; `reluConst_le`, `backFrom_le` |
| `vnnlib-proof` | `Cert.VerifiedVnnlib.unsat` | `NeuralNet.Vnnlib.unsat_sound` |
| `net-graph-bounds` | `Cert.VerifiedGraphNet.mem` | `NeuralNet.gEval_mem_gBounds` |
| `net-graph-proof` | `Cert.VerifiedGraphProof.holds`, `holds_any` | `NeuralNet.GraphProof.sound_all`, `goBack_le` |
| `net-graph-deployed` | `Cert.VerifiedGraphDeployed.holds`, `holds_any` | `NeuralNet.GraphProof.soundF_all`, `run_float` |
| `net-graph-slopes` | `Cert.VerifiedSlopes.lipschitz`, `monotone` | `NeuralNet.gEval_slope` |
| `neural-loop` | `Cert.VerifiedNeuralLoop.stays`, `limits_hold`; the same of `VerifiedPlantLoop` and `VerifiedFlowLoop` | `Control.NeuralLoop.step_mem`, `Plant.step_mem`, `Flow.period_mem` |
| `relu-float-bounds` | `Cert.VerifiedReluFloat.mem` | `NeuralNet.evalF_mem_boundsF` |
| `net-graph-float-bounds` | `Cert.VerifiedGraphFloat.mem` | `NeuralNet.gEvalF_mem_gBoundsF` |
| `relu-float-gap` | `Cert.VerifiedReluFloatGap.near` | `NeuralNet.evalF_near_gapsT` |
| `quantized-net-bounds` | `Cert.VerifiedQuantNet.mem`, `acc` | `NeuralNet.qEval_mem_qBounds`, `acc_le` |
| `quantized-net-gap` | `Cert.VerifiedQuantGap.near`, `acc`; `Cert.VerifiedQuantGapGraph.near`, `same_class` | `NeuralNet.qgGaps_near`, `NeuralNet.QuantGapGraph.near` |
| `relu-deployed` | `Cert.VerifiedReluDeployed.holds`, `holds_any` | `NeuralNet.Deployed.claims_of_near`, `any_of_near` |
| `relu-equivalence` | `Cert.VerifiedReluEquivalence.near` | `NeuralNet.eval_near_gapsE` |
| `error-rate-bound` | `Cert.VerifiedErrorRateBound.rejects` | `Statistics.binomial_Iic_le_of_le` |
| `conformal-coverage` | `Cert.VerifiedConformalCoverage.coverage` | `Statistics.exchangeable_coverage` |
| `smoothing-radius` | `Cert.VerifiedSmoothing.needs`, `rejects` | `Smoothing.stdGaussian_shift_ge`, `half_lt_prob` |
| `onnx-vnnlib-proof` | `Cert.VerifiedOnnxVnnlib.unsat` | `NeuralNet.Onnx.run_eq`, `graphOf_eval` |
| `quantized-graph-proof` | `Cert.VerifiedIntGraph.holds`, `fits` | `NeuralNet.IntGraph.sound`; `Requant.Law.run_mono` |
| `tree-ensemble-proof` | `Cert.VerifiedTreeEnsemble.claims_hold`, `above_holds`, `trends_hold` | in `Core/TreeEnsemble.lean` |
| `conformal-shift-monitor` | `Cert.VerifiedShiftMonitor.false_alarm`, `due`, `not_due` | `ShiftMonitor.mul_measure_raised_le` |
| `conformal-alarm`, `conformal-groups` | `Cert.CalibratedGroup.false_alarm`, `coverage` | `Statistics.exchangeable_group_alarm` |
| `conformal-risk-control` | `Cert.VerifiedRiskControl.risk_control` | `Statistics.exchangeable_risk_control` |

**What to read before you rely on a theorem.** Lean guarantees that the proof is right. It cannot know
whether the sentence says what you *mean*. For this, read the definitions that it uses. They are short:

| Definition | File in `Englib/Core/` |
|---|---|
| `Layer`, `eval`, `InBox` | `NeuralNet/Defs.lean` |
| `Farkas.Query`, `AnyClaim.Holds`, `InPoly` | `NeuralNet/Farkas/Defs.lean` |
| `Vnnlib.Formula.Holds`, `Term.eval` | `NeuralNet/Vnnlib/Defs.lean` |
| `GOp.evalR` | `NeuralNet/Graph.lean` |
| `EvalF`, `Neuron` | `NeuralNet/Rounded.lean` |
| `Rounds`, `TSum` | `Float/Error.lean` |
| `qEval` | `NeuralNet/Quantized/Defs.lean` |

---

# F. Limits and outlook

## 37 Limits

**Size.** Proofs with lines and cases reach about ten thousand neurons and five million weights, for small
changes of the inputs. When many cases are needed, the limit is lower: one to two thousand neurons. Ranges go
further. Image networks of industrial size are out of reach for proofs; for
them there is only randomized smoothing. Large language models are out of reach.

**Kinds of models.** Attention is proved for small blocks only, not for whole transformers. There are no
recurrent networks and no Gaussian processes. For decision trees, questions about
categories are not covered. For an integer network with convolutions, the bound of the gap to the original is
close for one or two convolutions only.

**Sets of inputs.** A box, or for `relu-proof` a box with linear conditions. There are no rotations of an
image, and no "all natural images". A box around an image also contains many pictures that no camera would
take.

**Machines.** `neural-loop` covers machines that are not linear, but we tried it with two and three numbers as
the state only. The work grows quickly with more. Delays are not covered.

**The device.** The rules of rounding are stated precisely. That your device follows them is for you to
verify. The same goes for the rounding of the inputs, before the network reads them.

**Parts that are trusted, not proved.** These are the part that reads JSON files, the parts that read VNN-LIB
and ONNX files, and, for the native program,
Lean's compiler. The Python function `onnx_nodes`, which section 19 uses, is not proved either;
`onnx-vnnlib-proof` does without it.

**Putting results together.** If you cover a range with several boxes, or add the gaps of several steps,
that last step is your own argument. No certificate writes it down.

**Data.** The sample must be fair, and must not have been used before. The monitor of section 23 detects many
changes, not all. If you make several claims from the same data, divide the risk among them.

**The question itself.** A proof of the wrong claim is still a proof. Nobody but you can check that the
claim is the one that matters.

## 38 Common questions

### The claims

**Is a proof better than a test?**
It answers another question. A test shows the behaviour on typical inputs. A proof excludes one fault on a
whole set. Use both.

**Is the real network proved, or a model of it?**
A model: the weights in the certificate, in exact arithmetic. The checks of section 16 then add the rounding
of the device.

**Small boxes around single images look artificial. Are they useful?**
They measure robustness, not much more. For engineering problems with few inputs it is different. "Every
flow, and a vibration up to 3 mm/s" is a real operating range, and the claim is a requirement.

**Do you prove that the network is accurate?**
No. Accuracy is about data. `error-rate-bound` gives a limit with a confidence.

**My claim is refused. What now?**
In this order: search for a counterexample with `relu_proof_certificate`; cut the box into cells; use lines
and cases in place of ranges; claim a little less; use a smaller network, or train it to be easy to prove.

### The method

**Why exact fractions? Is that not slow?**
They remove a whole class of doubts: there is no tolerance to discuss. Long fractions do cost time. So the
checker shortens them where this is safe. Slopes are rounded, since any slope is valid, and ranges are
rounded outwards.

**Is checking faster than searching?**
The times are often close. The checker repeats the last step of the search, exactly. What it saves is
everything that was tried and dropped.

**Can a rounding error in the search lead to a wrong proof?**
No. The search only suggests splits, slopes and multipliers. The checker calculates the rest itself.

**Why not use a solver for mixed-integer programs?**
It is a good way to search ([arXiv:1711.07356](https://arxiv.org/abs/1711.07356)). But such solvers round
too, so their answer also needs evidence that can be checked.

**Do you verify the training?**
No. Training only has to produce weights. But training *for* provability helps a lot
([arXiv:1711.00851](https://arxiv.org/abs/1711.00851)).

### The device

**Is your model of rounding the real standard, IEEE 754?**
It includes it. For rounding to the nearest number, this is proved. The model allows more than any one
machine does, so the bounds hold for all of them.

**Which order of the sums do you assume?**
None. Any order and any grouping are covered, with or without combined multiply-and-add instructions. So a
graphics card that gives slightly different results from run to run is covered too.

**What about "fast math" options?**
Reordered sums are covered. Replacing tiny numbers by 0 is covered if you declare it. Approximate divisions
and similar shortcuts are not.

**Why is the proved gap so much larger than the difference that I measure?**
The proof assumes that all the errors push the same way, in every layer. Real errors partly cancel. The
proved gap is a guarantee, not a forecast.

### The statistics

**Does "95 % confidence" mean that the claim is true with a probability of 95 %?**
No. It is a property of the method: used again and again, it gives a wrong limit in at most 5 % of the
cases.

**Is the promise of conformal prediction valid for each input?**
No, it is an average. It can be worse in one region and better in another. If this matters, calibrate each
group separately.

**What if the data change with time?**
Then the readings are no longer exchangeable, and the promise is lost. The checker lists this as something
that you must show. The monitor of section 23 raises an alarm for many
such changes.

### Lean and trust

**What exactly must I trust?**
With the native program: Lean's kernel, for the theorems; Lean's compiler and the part that reads the JSON
file; and that the definitions say what you mean. Inside Lean: only the kernel and the definitions. A
[weekly workflow](https://github.com/englib-community/Englib/actions/workflows/proof-checkers.yml) also has
the proofs verified by four independent programs (`lean4lean`, `nanoda`, `con-leche`, `con-ron`).

**Do you use `sorry` or `native_decide`?**
No. These are two shortcuts that would weaken a proof. The tests verify that every theorem rests on the
three standard axioms only.

**What if a theorem says the wrong thing?**
That is the right worry, since a proof cannot protect against a wrong definition. For this reason the
definitions are short, and the tests contain false claims that must be refused.

**What does this give me that a carefully written checker in C++ does not?**
The link between the program and the mathematics. The C++ program may be right. Here, that is a theorem.

**Do I need Lean to use it?**
No. The checker is a program of its own for Linux, macOS and Windows, with packages for several languages.

### Use in a project

**Can a certificate be part of a safety case?**
Yes, as evidence for one precise claim. It does not replace the argument around it. The check
[`assurance-case`](kinds/assurance-case.md) helps to structure one.

**What happens if the network is trained again?**
With `englib.proved`, the stored proof no longer fits, because it holds a fingerprint of the weights. On your
machine a new proof is searched. In continuous integration and in service, the program raises `StaleProof`.

**How do I know that the device has the same weights as the certificate?**
The report contains a fingerprint (SHA-256) of the certificate. Comparing the weights with the device is a
step of your own release process.

## 39 The state of the art, and what comes next

### Where the field stands

Verifiers for neural networks are compared every year in a competition. According to the report of 2026
([arXiv:2611.24114](https://arxiv.org/abs/2611.24114)):

- the best programs use the methods of this guide, lines and cases, on graphics cards;
- the problems go from a collision warning system with 5 inputs to image networks with millions of weights,
  small vision transformers, controllers and power networks;
- eight programs, among them the winner, gave at least one wrong answer, or one without the counterexample
  that they owed;
- a long-term goal is to require a proof for each answer "the property holds".

The last two points are the reason for Englib. Its place is not to search faster, but to make the answer
certain.

### How Englib compares

| Topic | Elsewhere | Englib today |
|---|---|---|
| Size | millions of weights, on graphics cards | about ten thousand neurons and five million weights, for small changes of the inputs |
| Certainty of the answer | mostly programs with rounding, not proved | exact, and proved in Lean |
| Rounding of the device | mostly ignored; proved for one kind of robustness ([arXiv:2603.13334](https://arxiv.org/abs/2603.13334)) | several formats, any order of the sums |
| Integers | some tools | plain layers and convolutions, by the named rounding rules of the common libraries, compared with the real programs |
| Transformers | small ones ([arXiv:2002.06622](https://arxiv.org/abs/2002.06622)) | a small attention block |
| Trees and boosted ensembles | yes ([arXiv:1906.03849](https://arxiv.org/abs/1906.03849), [arXiv:2402.14988](https://arxiv.org/abs/2402.14988)) | hundreds of trees, on boxes that are not too large |
| Controllers | nonlinear machines ([arXiv:2609.16298](https://arxiv.org/abs/2609.16298)) | small machines, linear or not, at every instant and without an end in time |
| Properties | VNN-LIB 2.0, with several networks in one property ([arXiv:2605.07451](https://arxiv.org/abs/2605.07451)) | most of versions 1.0 and 2.0, with ONNX files read by the checker |
| Data | many methods, few of them checked | error rate, conformal sets, smoothing, monitoring in service, all proved |

**Other work with machine-checked proofs.** [TorchLean](https://arxiv.org/abs/2602.22631) is the closest
project: neural networks in Lean 4, in the style of PyTorch. It covers much more, such as training and
attention. Englib goes further in other places: exact fractions, proof trees, integers, rounding in any
order, claims about data, and a small checker that runs without Lean. We have read the TorchLean paper, not
tested its code. Another verified program, written in Dafny, certifies single answers of networks that were
trained to change slowly ([arXiv:2505.06958](https://arxiv.org/abs/2505.06958)). PICID writes proofs in a
standard format for logic solvers ([arXiv:2503.12083](https://arxiv.org/abs/2503.12083)).

### What comes next

Products of two results were a missing building block. Now they are there, and they open four applications:

![One building block opens four applications](ml-guide/next-steps.svg)

In the order in which we think it helps most; the [roadmap](roadmap.md#machine-learning) has the details:

1. **Networks that model physics**, with a proved error from the equations themselves, so that fewer tests are needed.
2. **Longer attention networks**, and products in ONNX files.
3. **Closer bounds for integer networks** with many convolutions or maximum poolings.
4. **Evidence for assurance**: which objective of a standard each certificate supports.
5. **Still larger networks**: proofs found by verifiers on graphics cards.

### Projects to try

| Project | What it needs |
|---|---|
| Prove the operating range of your own network | sections 12, 13 and 16 |
| A network that controls the level of a tank | a model of the tank, and section 21 |
| A new activation function for graphs, such as GELU | its ranges and lines |
| Trends of your own XGBoost or LightGBM model | section 22 |
| Write our certificates directly from another verifier | Python only, no Lean |

The [beginner's guide](beginners-guide.md) and the page on [methods](methods.md) say how to start.

## 40 Glossary

| Word | Meaning | Section |
|---|---|---|
| **backward bound** | a bound found by going from the output back to the inputs, with lines | 7, 27 |
| **box** | a lowest and a highest value for each input | 2 |
| **cell** | one piece of a box that was cut | 6 |
| **certificate** | the file with the network, the claim and the evidence | 3 |
| **check** | one of the kinds of claims that Englib can verify, such as `relu-proof` | 3, 24 |
| **checker** | the program `englib-check` | 3 |
| **claim** | the sentence to prove | 2 |
| **complete** | able to show every true claim | 29 |
| **conformal prediction** | a set of answers that contains the truth with a chosen probability | 18, 33 |
| **counterexample** | an input for which the claim is false | 2 |
| **exchangeable** | every order of the data is equally likely | 33 |
| **gap** | the largest difference between two versions of a network, at the same input | 16, 31 |
| **decision tree** | questions with two answers each, that end in a number | 22 |
| **graph** | a network as a list of operations, called nodes | 19 |
| **interval propagation** | the calculation with ranges, layer by layer; also called IBP | 6, 26 |
| **kernel** | the small core of Lean that verifies every proof | 35 |
| **leaf** | one case at the end of a proof tree | 8 |
| **Lipschitz bound** | a limit on how fast the output can change | 15, 30 |
| **martingale** | the money of a player in a fair game; here, the signal of the monitor | 23 |
| **margin** | the score that we want to win, minus the other one | 2 |
| **multipliers** | numbers that combine known facts into the claim | 28 |
| **proof tree** | the splits and the cases of a proof | 8 |
| **quantisation** | replacing real numbers by integers with a scale | 16, 32 |
| **range** | a lowest and a highest value | 2 |
| **relaxation** | an easier problem that allows more than the true one | 27 |
| **ReLU** | the function `max(0, z)` | 5 |
| **sound** | accepts only what is true | 29 |
| **split** | looking at two cases separately | 8 |
| **unstable neuron** | a neuron whose sum may be positive or negative on the box | 27 |

## 41 References

All of them are free to read. To learn the subject from the beginning, start with the first one.

| Topic | Work |
|---|---|
| A textbook | Albarghouthi, *Introduction to Neural Network Verification*, [arXiv:2109.10317](https://arxiv.org/abs/2109.10317) |
| Small changes that fool a network | Szegedy et al., [arXiv:1312.6199](https://arxiv.org/abs/1312.6199) |
| Relaxation, and training for provability | Wong and Kolter, [arXiv:1711.00851](https://arxiv.org/abs/1711.00851) |
| Mixed-integer programs | Tjeng, Xiao and Tedrake, [arXiv:1711.07356](https://arxiv.org/abs/1711.07356) |
| Lines (CROWN) | Zhang et al., [arXiv:1811.00866](https://arxiv.org/abs/1811.00866) |
| Limits of one line for each neuron | Salman et al., [arXiv:1902.08722](https://arxiv.org/abs/1902.08722) |
| Lines and cases (β-CROWN) | Wang et al., [arXiv:2103.06624](https://arxiv.org/abs/2103.06624) |
| The problem is hard in general | Sälzer and Lange, [arXiv:2108.13179](https://arxiv.org/abs/2108.13179) |
| Verifiers fooled by rounding | Jia and Rinard, [arXiv:2003.03021](https://arxiv.org/abs/2003.03021) |
| Verified in theory, wrong on the device | Szász, Bánhelyi and Jelasity, [arXiv:2506.01054](https://arxiv.org/abs/2506.01054) |
| Randomized smoothing | Cohen, Rosenfeld and Kolter, [arXiv:1902.02918](https://arxiv.org/abs/1902.02918) |
| Conformal prediction | Angelopoulos and Bates, [arXiv:2107.07511](https://arxiv.org/abs/2107.07511) |
| Risk control | Angelopoulos et al., [arXiv:2208.02814](https://arxiv.org/abs/2208.02814) |
| Bets against a change of the data | Vovk, [arXiv:1906.09256](https://arxiv.org/abs/1906.09256); Liu, Prinster and Orabona, [arXiv:2610.17343](https://arxiv.org/abs/2610.17343) |
| Boosted trees | Calzavara et al., [arXiv:2402.14988](https://arxiv.org/abs/2402.14988) |
| Neural networks in Lean | TorchLean, [arXiv:2602.22631](https://arxiv.org/abs/2602.22631) |
| The competition of 2026 | Ladner et al., [arXiv:2611.24114](https://arxiv.org/abs/2611.24114) |

Inside the project: [roadmap](roadmap.md) · [certificate format](certificate-format.md) ·
[architecture](architecture.md) · [VNN-LIB properties](vnnlib.md) · [slides on machine
learning](https://englib-community.github.io/Englib/slides/ml-validation.html)
