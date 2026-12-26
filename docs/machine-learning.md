# Machine learning in Englib: the complete guide

This guide explains what Englib can prove about a trained neural network, how to use it, why it
is right, and where it stops. It is for an engineer who knows what a neural network is, wants to
use these checks, and wants to be able to answer a researcher's questions about them.

- **Ten minutes**: sections 1 to 3, then the [table of checks](#13-choose-the-right-check).
- **An hour**: the [examples](#4-install) (sections 4 to 13), with the code.
- **Before a discussion with researchers**: the [theory](#14-the-network-as-mathematics)
  (14 to 22), the [limits](#26-limits) and the [questions](#27-questions-researchers-ask).

There is a [PDF of this guide](https://englib-community.github.io/Englib/machine-learning.pdf) with pages of the size of a reMarkable 2.
All the data are invented. The Python here is run by the project's tests, and the results shown
are its real output.

*State of the project: 25 December 2026, development version after 0.9.4. Release 0.9.4 has three
of the eighteen checks: `relu-bounds`, `relu-proof` (one claim on a box) and `relu-float-bounds`. The others need the development version until the next release.*

## Contents

**Understand**: [1 The idea](#1-the-idea) · [2 What is proved](#2-what-is-proved-and-what-is-not) ·
[3 The example](#3-the-example-a-pump-monitor)

**Use**: [4 Install](#4-install) · [5 Output bounds](#5-output-bounds) ·
[6 Proof trees](#6-proof-trees) · [7 VNN-LIB files](#7-vnn-lib-files) ·
[8 Trends and sensitivity](#8-trends-and-sensitivity) ·
[9 From the model to the device](#9-from-the-model-to-the-device) ·
[10 Error rate](#10-the-error-rate-on-data) · [11 Conformal sets](#11-knowing-when-not-to-answer) ·
[12 Larger networks](#12-convolutions-softmax-and-onnx) ·
[13 Choose a check](#13-choose-the-right-check)

**Theory**: [14 The network](#14-the-network-as-mathematics) ·
[15 Intervals](#15-interval-propagation) · [16 Triangles](#16-the-triangle-relaxation) ·
[17 Farkas proofs](#17-farkas-multipliers-and-proof-trees) ·
[18 Completeness and cost](#18-completeness-and-cost) · [19 Slopes](#19-slopes) ·
[20 Floating point](#20-floating-point) · [21 Integers and equivalence](#21-integers-and-equivalence) ·
[22 Statistics](#22-statistics)

**Lean**: [23 Reading Lean](#23-reading-lean) · [24 A theorem from end to end](#24-a-theorem-from-end-to-end) ·
[25 Map of the theorems](#25-map-of-the-theorems)

**Discuss**: [26 Limits](#26-limits) · [27 Questions](#27-questions-researchers-ask) ·
[28 Perspectives](#28-perspectives) · [29 Glossary](#29-glossary) · [30 References](#30-references)

---

# Understand

## 1 The idea

A test tries some inputs. The next input may be the one that goes wrong. For a neural network this
is a real concern: small changes of the input can change the answer
([arXiv:1312.6199](https://arxiv.org/abs/1312.6199)).

A **proof** covers every input of a set at once: "for every flow, and every vibration up to
3 mm/s, the monitor says *normal*". Englib separates two jobs:

- **finding** the proof, which is hard, and may use any program, a GPU, or rounding;
- **checking** it, which is simple, exact, and is itself proved correct.

![The path from a trained network to a proved claim](ml-guide/pipeline.svg)

The file between the two is a **certificate**. It holds the weights, the set of inputs, the claim,
and enough evidence to check the claim again. The program `englib-check` recomputes the evidence with
exact fractions. A theorem in [Lean](https://lean-lang.org), a language for proofs checked by computer,
says once and for all: *if the check passes, the claim is true*.

So a bug in the training code, in the search, or in our Python cannot give a false "accepted". It can
only give a refusal.

## 2 What is proved and what is not

![Four levels of claims about a network](ml-guide/claims.svg)

| Claim | What you get | What you must bring |
|---|---|---|
| The network as a function | a theorem about **every** input of the set | the right weights and the right set |
| The network as deployed | a bound on its distance to the exact network | a device that follows the stated arithmetic |
| The network on data | a probability statement | a fair sample |
| The network in the world | nothing | tests, standards, engineering judgement |

Three sentences to remember:

1. A proof is about the **model**: the numbers in the certificate, and the set you chose.
2. "Refused" means **not shown**. It does not mean false, unless you also get a counterexample.
3. Nothing here says that a real pump, car or aircraft is safe. See the
   [disclaimer](../DISCLAIMER.md).

## 3 The example: a pump monitor

A small network watches a centrifugal pump. It reads two numbers, both scaled to run from 0 to 1:

- the **flow**, as a share of its range;
- the **vibration**, where 1 means 10 mm/s.

It gives two scores, *normal* and *alarm*. The larger one wins. A healthy pump vibrates least near its
best flow and more on both sides, so the right limit is a curve.

![Readings, the network's decision line and the box to prove](ml-guide/pump-map.svg)

The network has two inputs, two hidden layers of 4 neurons with ReLU (`max(0, z)`), and two outputs.
We ask of it what an engineer would ask:

| Question | Section |
|---|---|
| Can it raise a false alarm while the vibration is at most 3 mm/s? | 5, 6, 7 |
| Does more vibration always bring it closer to an alarm? | 8 |
| Does the answer survive half precision, 8-bit integers, pruning? | 9 |
| How often is it wrong? When should it hand over to a person? | 10, 11 |

---

# Use

## 4 Install

The producer is a Python package. The checker is one native program of a few megabytes, with no
Lean or Python inside.

```bash
pip install "englib-cert[numpy,check]"
```

For the checks that are newer than the last release, build the development version once (about
5 GB of downloads, see the [tutorial](tutorial.md)):

```bash
git clone https://github.com/englib-community/Englib && cd Englib
lake exe cache get && lake build
export PYTHONPATH=$PWD/python ENGLIB_HOME=$PWD
```

Now the network. The weights were trained by [`pump.py`](ml-guide/pump.py) and rounded to two
decimals. `Fraction` keeps them exact: `0.1` is 1/10, not the nearest binary number.

```python
from fractions import Fraction as F
from englib_cert import check, relu_eval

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

def ask(*certificates):
    """Check certificates and print one line for each."""
    for r in check(list(certificates)):
        print("ACCEPTED" if r.ok else "REFUSED ", r.verdict if r.ok
              else r.error)

normal, alarm = relu_eval(NET, [F("0.5"), F("0.2")])
print(f"normal {float(normal):.2f}, alarm {float(alarm):.2f}")
```

```text
normal 2.29, alarm -2.09
```

With PyTorch, take the weights as they are. A stored float is a fraction with a power of two below,
so nothing is rounded:

<!-- not run -->
```python
NET = [(m.weight.tolist(), m.bias.tolist())
       for m in model if isinstance(m, torch.nn.Linear)]
```

Input scaling belongs to the network: fold it into the first layer, or state the box in scaled
units.

## 5 Output bounds

**Question.** For every flow and every vibration from 0 to 0.3, is the margin
"alarm − normal" below 0?

The margin is one number, so we merge the last layer into one row. Bounding the two scores
separately would forget that they move together.

```python
from englib_cert import relu_bounds, relu_bounds_certificate

last_w, last_b = NET[-1]
MARGIN = NET[:-1] + [([[a - n for n, a in zip(*last_w)]],
                      [last_b[1] - last_b[0]])]
LOW, HIGH = [0, 0], [1, F("0.3")]      # flow, vibration

for splits in ([1, 1], [8, 4], [32, 4]):
    low, high = relu_bounds(MARGIN, LOW, HIGH, splits)
    print(splits, f"margin between {float(low[0]):.2f}"
                  f" and {float(high[0]):.2f}")

ask(relu_bounds_certificate(layers=MARGIN, input_low=LOW,
        input_high=HIGH, output_low=[-30], output_high=[0]),
    relu_bounds_certificate(layers=MARGIN, input_low=LOW,
        input_high=HIGH, output_low=[-30], output_high=[0],
        splits=[32, 4]))
```

```text
[1, 1] margin between -25.83 and 8.58
[8, 4] margin between -13.81 and 1.21
[32, 4] margin between -12.38 and -0.19
REFUSED  outputHigh[0]: the propagated bound 8.58009 on the cell from [0, 0] to [1, 0.3] is above the claimed 0; a finer split (splits) may tighten it
ACCEPTED bounded
```

The first certificate is refused although the claim is true: one pass of intervals over the whole
box is too coarse. Cutting the box into 32 × 4 cells is enough. The picture shows the price: the
interval bound comes down slowly, cell by cell.

![Bound of the margin against the number of cells](ml-guide/splits.svg)

**Stay where the network was trained.** Give the training inputs, and a box outside their range is
refused:

```python
grid = [[F(i, 10), F(j, 10)] for i in range(11) for j in range(11)]
ask(relu_bounds_certificate(layers=MARGIN, input_low=[0, 0],
        input_high=[1, F("1.2")], training=grid))
```

```text
REFUSED  inputLow, inputHigh: the box goes outside the range of the training inputs (a network is not validated there)
```

This looks at one input at a time. An unusual *combination* of usual values is not detected.

## 6 Proof trees

Cells cost a factor for each input: 10 parts along 20 inputs is 10²⁰ cells. A proof tree cuts where
it matters instead: on the sign of a neuron.

```python
from englib_cert import relu_proof_certificate

proof = relu_proof_certificate(
    layers=NET, input_low=LOW, input_high=HIGH,
    objective=[-1, 1], bound=F("-0.8"))    # alarm - normal <= -0.8
ask(proof)

tampered = dict(proof, bound="-19/20")     # claim more than was proved
print("tampered:", "accepted" if check([tampered])[0].ok else "refused")
```

```text
ACCEPTED proved
tampered: refused
```

The search needed three cuts, so four leaves. The checker needs about a hundredth of a second. With the
claim changed to −0.95 the same evidence no longer works, and the checker says at which leaf.

**When the claim is false** you get an input that breaks it, computed exactly:

```python
from englib_cert import ReluCounterexample

for top in ("0.32", "0.33", "0.34"):
    try:
        relu_proof_certificate(layers=NET, input_low=[0, 0],
            input_high=[1, F(top)], objective=[-1, 1], bound=0)
        print(top, "proved: no alarm")
    except ReluCounterexample as e:
        flow, vibration = map(float, e.input)
        print(top, f"false alarm at flow {flow:.2f},"
                   f" vibration {vibration:.2f}")
```

```text
0.32 proved: no alarm
0.33 proved: no alarm
0.34 false alarm at flow 0.53, vibration 0.34
```

So the monitor is silent for certain up to 3.3 mm/s, and not up to 3.4 mm/s. That is a design number:
it can be compared with the requirement.

**Richer questions**, with the same function:

| You want | Give |
|---|---|
| an input set that is not a box, `a · x ≤ b` | `input_constraints=[(a, b), …]` |
| several claims at once (this class beats all others) | `claims=[(objective, bound), …]` |
| at least one of several claims, input by input | `any_of=[…]` |

`any_of` also states an *if … then*. "If there is an alarm, the vibration is at least 0.3", over
the whole range, is "no alarm, or vibration ≥ 0.3":

```python
ask(relu_proof_certificate(
    layers=NET, input_low=[0, 0], input_high=[1, 1],
    any_of=[{"objective": [-1, 1], "bound": 0},        # no alarm
            {"inputs": [0, -1], "bound": "-3/10"}]))   # vibration >= 0.3
```

```text
ACCEPTED proved
```

Reference: [`relu-proof`](kinds/relu-proof.md).

## 7 VNN-LIB files

[VNN-LIB](https://www.vnnlib.org) is the common property format of verification tools, used by their
yearly competition ([arXiv:2301.05815](https://arxiv.org/abs/2301.05815)). In its convention the file
describes the **counterexample**. The property holds when nothing fits the description: the answer is
`unsat`.

```python
from englib_cert.vnnlib import (VnnlibCounterexample,
                                vnnlib_proof_certificate)

PROPERTY = """
(declare-const X_0 Real)   ; flow
(declare-const X_1 Real)   ; vibration
(declare-const Y_0 Real)   ; normal
(declare-const Y_1 Real)   ; alarm
(assert (>= X_0 0.0)) (assert (<= X_0 1.0))
(assert (>= X_1 0.0)) (assert (<= X_1 0.3))
(assert (>= Y_1 Y_0))      ; what must not happen: an alarm
"""
ask(vnnlib_proof_certificate(PROPERTY, NET))

try:
    vnnlib_proof_certificate(PROPERTY.replace("0.3)", "0.4)"), NET)
except VnnlibCounterexample as e:
    print("sat: flow %.3f, vibration %.3f" % tuple(map(float, e.input)))
```

```text
ACCEPTED unsat
sat: flow 0.544, vibration 0.374
```

The checker reads the text itself, so no translation has to be trusted. Two warnings:

- some files describe the *wanted* outputs instead. The text cannot tell you which. Read it;
- the accepted subset is on the page [VNN-LIB properties](vnnlib.md).

## 8 Trends and sensitivity

**Question.** With the flow fixed, does more vibration always bring the monitor closer to an alarm?
A monitor that breaks this trend somewhere would be hard to defend.

```python
from englib_cert import net_graph_slopes_certificate

nodes = []                       # the same network, as a graph
for i, (W, b) in enumerate(MARGIN):
    nodes += [{"op": "relu"}] * (i > 0)
    nodes += [{"op": "dense", "weights": W, "bias": b}]

def grows_with_vibration(low, high):
    return net_graph_slopes_certificate(
        nodes=nodes, input_low=low, input_high=high,
        monotone=[{"output": 0, "input": 1,
                   "direction": "increasing"}])

ask(grows_with_vibration([0, 0], [1, 1]))

boxes = [([F(i, 3), F(j, 4)], [F(i + 1, 3), F(j + 1, 4)])
         for i in range(3) for j in range(4)]
results = check([grows_with_vibration(*b) for b in boxes])
print(sum(r.ok for r in results), "of", len(results), "boxes accepted")
```

```text
REFUSED  monotone: the slopes of output 0 with respect to input 1 lie in [-3.011712, 34.57205], which does not show it increasing; a smaller box may
12 of 12 boxes accepted
```

![Least slope on each of the twelve boxes](ml-guide/slopes.svg)

One box is too coarse, twelve are enough. The step from twelve boxes to the whole range is ours, and
short: with the flow fixed, raise the vibration from box to box; the margin grows in each.

**Sensitivity.** The same check bounds how far the output moves. Near the usual working point:

```python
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

So a vibration sensor that is wrong by 0.01 (0.1 mm/s) moves the margin by at most 0.31 there.

## 9 From the model to the device

The proof so far is about exact arithmetic. The device rounds. Verifiers that ignore this can be
fooled on purpose ([arXiv:2003.03021](https://arxiv.org/abs/2003.03021),
[arXiv:2506.01054](https://arxiv.org/abs/2506.01054)). Englib's answer is a
**budget**:

> We proved a margin of 0.8. If the device's two scores are together within 0.8 of the exact ones,
> the claim still holds on the device.

Each kind of deployment has a check that bounds this distance, called the **gap**, at every input of
the box.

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

For 8-bit integers, choose the scales, then bound the gap of the integer network that results:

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

![Gap of each deployment against the proved margin](ml-guide/budget.svg)

What to take from this:

- **binary32** costs almost nothing here, **binary16** a fifth of the budget, **int8** most of it;
- **bfloat16** alone is not shown to work, but with sums kept in binary32, as accelerators do, it is;
- "not shown" is about the worst case. A run at random inputs is usually far closer;
- distances add. Pruned *and* run in binary16: bound each step and add the gaps, or state the proof on
  the pruned network from the start.

**One certificate for the device.** The budget is a way to think. To claim something, let one certificate do
the sum. In [`relu-deployed`](kinds/relu-deployed.md) the claim is about the scores **as computed**, and the
checker takes the gap off by itself:

```python
from englib_cert import DeployedMarginError, relu_deployed_certificate

claim = dict(layers=NET, input_low=LOW, input_high=HIGH,
             objective=[-1, 1], bound=0, splits=[32, 4])
int8 = dict(layers=layers, output_scales=scales,
            input_scale=F(1, 255), input_min=-128, input_max=127,
            rounding="tiesAway")
ask(relu_deployed_certificate(**claim, fmt="binary16"),
    relu_deployed_certificate(**claim, integers=int8))
try:
    relu_deployed_certificate(**claim, fmt="bfloat16")
except DeployedMarginError:
    print("bfloat16: not enough margin")
```

```text
ACCEPTED proved
ACCEPTED proved
bfloat16: not enough margin
```

This is the statement to put in a report: *for every flow, and every vibration up to 3 mm/s, the scores
computed in half precision, in any order of the sums, never raise an alarm.*

Two sister checks bound the outputs of the deployed network directly, without a reference:
[`relu-float-bounds`](kinds/relu-float-bounds.md) and
[`quantized-net-bounds`](kinds/quantized-net-bounds.md).

## 10 The error rate on data

A proof about the function says nothing about how often it is wrong. That needs data. We draw 500
labelled readings that were not used for training:

```python
import math, random
from englib_cert import error_rate_bound_certificate

def items(seed, n):
    """Invented readings: (flow, vibration, is it an alarm?)."""
    rng = random.Random(seed)
    out = []
    for _ in range(n):
        q, v = rng.random(), rng.random()
        limit = 0.35 + 1.2 * (q - 0.5)**2 + rng.gauss(0, 0.05)
        out.append((q, v, int(v > limit)))
    return out

def probabilities(q, v):
    """Softmax of the two scores."""
    n, a = map(float, relu_eval(NET, [F(q), F(v)]))
    p = 1 / (1 + math.exp(n - a))
    return 1 - p, p

wrong = [int((probabilities(q, v)[1] > 0.5) != bool(y))
         for q, v, y in items(7, 500)]
c = error_rate_bound_certificate(risk=F(1, 20), outcomes=wrong)
print(sum(wrong), "errors in", len(wrong), "- bound", c["bound"])
ask(c)
```

```text
17 errors in 500 - bound 0.0506
ACCEPTED bounded
```

The observed rate is 3.4 %. The claim is weaker and honest: at 95 % confidence, the true rate is at most
5.06 %. If it were higher, seeing so few errors would have a chance below 5 %.

![Exact binomial tail and the rejected error rates](ml-guide/error-rate.svg)

**Rule of three.** With no error at all in `n` items, the bound is about `3 / n`. To show less than
1 in 1000 you need about 3000 items without an error.

## 11 Knowing when not to answer

**Conformal prediction** ([arXiv:2107.07511](https://arxiv.org/abs/2107.07511)) turns scores into a
**set** of answers. With a chosen probability, here 99 %, the set holds the truth. If the set has two
answers, a person should look.

```python
from englib_cert import (conformal_coverage_certificate,
                         conformal_threshold, prediction_set)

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

![Sorted calibration scores and the threshold](ml-guide/conformal.svg)

At 5 % risk one answer is nearly always enough. At 1 % risk the monitor says "I am not sure" for
102 readings out of 1000. (The 94.6 % is one sample. The promise of 95 % is about the average over many.)
No accuracy of the network is assumed. A poor network gets large sets, not
wrong promises.

The promise is an average over calibration sets and new readings. It is not a promise for each reading,
each class, or this calibration set. It needs the new readings to be like the calibration ones.

### A radius for a network of any size

Proofs look at the weights, and do not reach the largest networks. **Randomized smoothing**
([arXiv:1902.02918](https://arxiv.org/abs/1902.02918)) only looks at answers. Add Gaussian noise to an input, many
times, and count the classes. The *smoothed* classifier gives the most frequent one. If it comes often enough, no
input close to this one can have another most frequent answer.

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

A [`smoothing-radius`](kinds/smoothing-radius.md) says that, at confidence 0.999, **every** input within that Euclidean
distance keeps the class. It is weaker than a proof of the network: it has a risk, it is about the classifier with
noise, and it trusts that the samples are what they should be. But the classifier may be of any kind and any size, and
the check takes a hundredth of a second.

Why it holds: along the direction of a shift, the noise is one normal variable. Among the sets with a given
probability, a half-line loses the most when this variable is shifted (the Neyman–Pearson lemma). So a class with a
probability of at least `Φ(R / σ)` keeps more than a half within `R`, with `Φ` the normal distribution function. This is
the theorem `Smoothing.stdGaussian_shift_ge`, for any measurable set and any finite dimension.

## 12 Convolutions, softmax and ONNX

Real networks have more in them. The `net-graph-…` checks take a list of operations, each reading
earlier results:

| Group | Operations |
|---|---|
| Linear | `dense`, `sparse`, `conv2d`, `scale` (batch normalisation at inference), `add` (residual connections) |
| Piecewise linear | `relu`, `leakyRelu` (any slope), `maxpool2d`, `maxpool`, `globalMaxPool` |
| Smooth | `sigmoid`, `tanh`, `softmax` |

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

Intervals stop at some point. Allow a change of 0.15 per pixel, and they no longer show the claim, although it
is true. A [`net-graph-proof`](kinds/net-graph-proof.md) carries the claim **backward** through the convolutions,
the residual connection and the pooling, and splits neurons when it must:

```python
from englib_cert import GraphCounterexample, net_graph_proof_certificate

def images(eps):
    return dict(input_low=[max(F(0), p - eps) for p in image],
                input_high=[min(F(1), p + eps) for p in image])

wide = images(F("0.15"))
lowest = graph_bounds(margin, wide["input_low"], wide["input_high"])[0][0]
print(f"intervals: margin at least {float(lowest):.2f}")
others = [k for k in range(3) if k != best]
claims = [([int(j == k) - int(j == best) for j in range(3)], 0)
          for k in others]                      # no other class wins
ask(net_graph_proof_certificate(nodes=net, claims=claims, **wide))
try:
    net_graph_proof_certificate(nodes=net, claims=claims, **images(F("0.5")))
except GraphCounterexample as e:
    y = graph_eval(net, e.input)
    print("change of 0.5: an image becomes class", y.index(max(y)))
```

```text
intervals: margin at least -0.44
ACCEPTED proved
change of 0.5: an image becomes class 0
```

These scores are exact numbers. A [`net-graph-deployed`](kinds/net-graph-deployed.md) makes the same claim about
the scores **as computed** in half precision, whatever the order of the sums:

```python
from englib_cert import net_graph_deployed_certificate

half = net_graph_deployed_certificate(nodes=net, claims=claims, fmt="binary16",
                                      **images(F("0.12")))
ask(half)
ask(dict(half, format="bfloat16"))              # a coarser format: the proof does not hold
```

```text
ACCEPTED proved
REFUSED  not proved: claim 0 at the leaf at the root: the backward bound leaves room for -0.390928, which must be at least 0; split more or give better slopes
```

The ONNX reader is a small Python module, with no `onnx` package. It is **not** proved: the certificate
is about the operations it returns. Compare a few outputs with your runtime.

### A network that steers a machine

A property of the network says what it answers, not what the machine does with the answers, step after step. A
[`neural-loop`](kinds/neural-loop.md) is about the two together:

> `x⁺ = A x + B (net(x + e) + v) + w`

with a disturbance `w`, an error `v` of the command and an error `e` of the measured state, each bounded and otherwise
free at every step. Here is a plant with one state that grows by half at each step without control. The network
is one tanh, so its command is at most 1:

```python
from englib_cert import neural_loop_certificate, neural_loop_regions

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

The certificate holds a chain of regions. Each one goes into the next, and the last one into itself. So, by
induction, **the state stays in them for ever**. The network cannot hold the plant from 2: there, the plant grows by
1 and the command takes back less than 1.

`examples/python/neural_pendulum.py` does it for an inverted pendulum, with a network of 12 hidden neurons:

![Nested regions of the pendulum with motions inside](ml-guide/loop.svg)

The regions are proved for *every* motion; the simulated ones only show a few. The plant must be linear: what the
model leaves out goes into the bound of the disturbance, on the region where that bound holds.

What each family covers:

| Check | Dense ReLU | Graphs | Smooth activations | Proof trees |
|---|---|---|---|---|
| `relu-bounds` | yes | | | |
| `relu-proof`, `vnnlib-proof` | yes | | | yes |
| `net-graph-bounds` | yes | yes | yes | |
| `net-graph-proof` | yes | yes | sigmoid, tanh; softmax by its range | yes |
| `net-graph-deployed` | yes | yes | the same | yes |
| `net-graph-slopes` | yes | yes | not softmax | |
| `net-graph-float-bounds` | yes | yes | with a declared library accuracy | |

## 13 Choose the right check

![Questions and the check that answers each](ml-guide/chooser.svg)

| Check | It proves |
|---|---|
| [`relu-bounds`](kinds/relu-bounds.md) | outputs stay in a box |
| [`relu-proof`](kinds/relu-proof.md) | linear claims on the output, by case splits |
| [`vnnlib-proof`](kinds/vnnlib-proof.md) | a VNN-LIB file has no counterexample |
| [`net-graph-bounds`](kinds/net-graph-bounds.md) | bounds, for graphs of operations |
| [`net-graph-proof`](kinds/net-graph-proof.md) | linear claims, for graphs of operations, by case splits |
| [`net-graph-deployed`](kinds/net-graph-deployed.md) | the same, for the graph as run in floating point |
| [`net-graph-slopes`](kinds/net-graph-slopes.md) | trends and Lipschitz bounds |
| [`neural-loop`](kinds/neural-loop.md) | the state of a plant that a network steers stays in regions, for ever |
| [`relu-float-bounds`](kinds/relu-float-bounds.md) | bounds, as run in floating point |
| [`net-graph-float-bounds`](kinds/net-graph-float-bounds.md) | the same for graphs |
| [`relu-float-gap`](kinds/relu-float-gap.md) | distance between float and exact |
| [`quantized-net-bounds`](kinds/quantized-net-bounds.md) | bounds of an integer network, no overflow |
| [`quantized-net-gap`](kinds/quantized-net-gap.md) | distance between integer and reference |
| [`relu-deployed`](kinds/relu-deployed.md) | linear claims on the network as it runs, in float or integers |
| [`relu-equivalence`](kinds/relu-equivalence.md) | distance between two networks of one shape |
| [`error-rate-bound`](kinds/error-rate-bound.md) | upper confidence bound of an error rate |
| [`smoothing-radius`](kinds/smoothing-radius.md) | a radius for a classifier of any size, at a confidence |
| [`conformal-coverage`](kinds/conformal-coverage.md) | coverage of prediction sets |


The Python function of a check has its name with underscores and `_certificate`:
`relu_bounds_certificate` for `relu-bounds`. Each link leads to the page of the check, with its JSON.

Two general checks also serve models: [`area-metric`](kinds/area-metric.md) compares predictions with
measurements, and [`error-accumulation`](kinds/error-accumulation.md) bounds errors carried through a
loop. Any language can write the JSON; the [schemas](certificate-format.md) are public.

**In a project**, keep the certificate with the model, check it in continuous integration, and record
the report. `check(certificates, report=True)` adds the SHA-256 of the certificate, the version of
Englib and the name of the Lean guarantee.

---

# Theory

## 14 The network as mathematics

A network is a list of layers. Layer `ℓ` first computes `z = W x + b`, then `a = max(0, z)`, which is
the input `x` of the next layer. The last layer has no `max`. In Lean:

<!-- from Englib/Core/NeuralNet/Defs.lean -->
```lean
/-- The output of the network: affine layers with `relu` between them, none after the last. -/
def eval : List Layer → List Rat → List Rat
  | [], x => x
  | [L], x => affine L x
  | L :: Ls, x => eval Ls (relu (affine L x))
```

**Exact numbers.** `Rat` is the type of fractions. Sums, products and comparisons of fractions are exact,
and a float is a fraction. So the network in the theorem is the network in the file, with no
"approximately".

**A box** is a lower and an upper bound for each input. `InBox l u x` says `l ≤ x ≤ u` for every
component, with equal lengths. All the claims have the form

> for every `x` with `InBox l u x`, something holds of `eval net x`.

**Why fractions and not real numbers?** Every number a computer can feed to the network is a fraction.
For the graph checks, whose `sigmoid` and `tanh` are not fractions, the meaning is stated over the real
numbers (`GOp.evalR`), and the bounds are still fractions.

## 15 Interval propagation

**Rule.** If each `xᵢ` lies in `[lᵢ, uᵢ]`, the least value of `w · x` takes `lᵢ` where `wᵢ ≥ 0` and `uᵢ`
where `wᵢ < 0`. The greatest value takes the other ends. `max(0, ·)` keeps the order. Repeat layer by
layer.

Take the smallest network that shows the problem, `y = max(0, x₁ + x₂) + max(0, x₁ − x₂)` on
`[−1, 1]²`:

![Intervals through the toy network](ml-guide/toy-net.svg)

**Why it is right.** Each step sends a box that holds the values into a box that holds the next values.
By induction on the layers, the last box holds the output. That is theorem
`NeuralNet.eval_mem_bounds`.

**Why it is loose.** Each `z` is treated as if it were free of the others. `z₁ = 2` needs `x₂ = 1`,
`z₂ = 2` needs `x₂ = −1`. This is called the **dependency problem**.

**What cells do.** With cells of width `h`, the error is at most a constant times `h`, so it goes to 0.
On the toy the bound is `2 + 2/k` with `k × k` cells. But the constant grows with the depth, and the
number of cells with a power of the number of inputs.

![Bounds of the toy network by method](ml-guide/toy-bounds.svg)

**When it is exact.** If every path from an input to the output has the same sign, one corner of the
box gives the extreme, and intervals reach it with no loss. Our first version of the pump monitor, with
an alarm that only grows with each input, was of this kind: one pass gave the exact answer. In theory,
networks that suit intervals are always available: for any continuous function there is a network close
to it whose interval bounds are nearly exact ([arXiv:1909.13846](https://arxiv.org/abs/1909.13846)).
Finding them by training is another matter.

## 16 The triangle relaxation

To do better, keep the links between neurons as linear inequalities. A ReLU over an interval `[l, u]`
has three cases:

![The three cases of a ReLU](ml-guide/triangle.svg)

The unstable case replaces two lines by the smallest convex set that holds them, a triangle. The result
is a **linear program**: maximise a linear function under linear constraints.

On the toy: `l = −2`, `u = 2`, so `a ≤ (z + 2) / 2`. Then

> `y = a₁ + a₂ ≤ (z₁ + z₂ + 4) / 2 = (2 x₁ + 4) / 2 = x₁ + 2 ≤ 3`.

Better than 4, because the `x₂` cancelled. Still not 2. This is a known barrier: relaxing each neuron on
its own leaves a gap that no cleverer dual method of this family removes
([arXiv:1902.08722](https://arxiv.org/abs/1902.08722)). To close it, split cases.

## 17 Farkas multipliers and proof trees

**Splitting.** An unstable neuron is either off (`z ≤ 0`, so `a = 0`) or on (`z ≥ 0`, so `a = z`). In each
case its ReLU is exactly linear. Splitting a few neurons is often enough:

![The proof tree of the toy network](ml-guide/tree.svg)

**The evidence at a leaf.** How do you convince a sceptic that a linear program has no value above the
bound? You do not show the solver's work. You show **multipliers** (Farkas' lemma, the certificate side of
linear programming duality): numbers that combine the known facts into the claim.

The checker knows these facts, each written as "something ≥ 0" or "something = 0":

| Fact | Holds when | Multiplier |
|---|---|---|
| `z − W x − b = 0` | always | any sign |
| `a − z ≥ 0` | always | ≥ 0 |
| `u (z − l) / (u − l) − a ≥ 0` | `l < 0 < u` | ≥ 0 |
| `a − z = 0` | `l ≥ 0` | any sign |
| `b − a · x ≥ 0` | an input constraint | ≥ 0 |
| "claim `i` is broken" | with `any_of`, by contradiction | ≥ 0 |

To prove `t ≥ 0`, where `t = bound − c · y`, the checker computes `R = t − Σ m · fact`, a linear form,
and its least value over the intervals of the variables. If that is at least 0, then

> `t = R + Σ m · fact ≥ 0 + 0`.

**By hand, leaf 3 of the toy.** The claim is `t = 2 − y`. All multipliers are −1:

| Subtract −1 × | The form becomes |
|---|---|
| | `2 − y` |
| `y − a₁ − a₂ = 0` | `2 − a₁ − a₂` |
| `a₁ − z₁ = 0` and `a₂ − z₂ = 0` | `2 − z₁ − z₂` |
| `z₁ − x₁ − x₂ = 0` and `z₂ − x₁ + x₂ = 0` | `2 − 2 x₁` |

With `x₁ ≤ 1` the least value is 0. Done: `y ≤ 2` in this leaf.

**Any multipliers are safe.** The checker does not ask where they come from or whether they are optimal.
A solver may compute them with rounding. If they are poor, the least value is below 0 and the leaf is
refused. This is the reason why a floating-point search can end in an exact proof.

**Three refinements.**

- A **lemma** node proves a tighter interval of one variable once, for all the leaves below it.
- A split may also cut an input, or any variable at any value.
- When a region is empty, the multipliers show that its facts contradict each other. The producer finds
  them with a second linear program that measures the least total violation of the facts.

**Backward bounds: the same proof, much smaller.** Writing every multiplier is wasteful. One fact does the
work of the table above. On an interval `[l, u]`, and for **any** slope `d`,

> `A · max(0, z) ≥ d z + k`, with `k` the least of `A · max(0, z) − d z` at `z = l`, `z = u` and `z = 0`.

It is true because the difference is linear on each side of 0, so it is least at an end or at the corner.
In the library this is `NeuralNet.Farkas.reluConst_le`. Now go back through the network:

1. start from `bound − c · y`;
2. replace each ReLU of the last hidden layer by such a line, and put `z = W x + b` in its place;
3. do the same one layer down, until only the inputs are left;
4. take the ends of the box.

On the toy, without a split: `2 − a₁ − a₂` with the slopes −1/2 gives `2 − x₁ − 2`, at least −1. So `y ≤ 3`, the
bound of the triangles. In leaf 3 the slopes are −1, and the bound is 0 again.

So a leaf needs no numbers at all, or a few slopes. This is the method known as CROWN
([arXiv:1811.00866](https://arxiv.org/abs/1811.00866)), and with slopes that use the splits, β-CROWN
([arXiv:2103.06624](https://arxiv.org/abs/2103.06624)). Here every step is done in exact arithmetic.

**On a graph** (convolutions, residual connections), each node gathers the coefficients that come back to it. An
affine map gives its rows. A sum passes its coefficients to both terms, so `x − x` cancels exactly, which
intervals cannot see. A maximum has a line too: for **any** slopes `d_j`,

> `A · max(x) ≥ Σ d_j x_j + k`, with `k` the least over which entry is the maximum.

The sigmoid is convex below 0 and concave above. So a line lies below it on an interval as soon as it lies below a
tangent on the convex side, and below the curve at the ends on the concave side. tanh follows, and the lines above,
by symmetry. On `[−1, 1]`, the gap between the two lines of tanh is 0.11 on average, and that of its box 1.52.

The theorems are `GraphProof.goBack_le`, `maxConst_le` and `SmoothLine.sigConst_le`, for every *real* input.

**Ranges first.** The bound is only as good as the intervals `[l, u]`. A node `{"ranges": true}` asks the
checker to tighten the interval of every neuron by its own backward bound, layer by layer. This matters more
than anything else: see the table of section 18.

**How the producer searches.** It looks for a counterexample by descent. Then, at each node, it computes the
backward bound in floating point and improves the slopes by a few steps of ascent. If the bound is good
enough, the node is a leaf. Otherwise it splits the neuron whose triangle costs the most. A claim that holds
with equality, or an input set that is not a box, goes to a second search. That one solves a linear program at
each node and writes the multipliers.

## 18 Completeness and cost

**Sound**: an accepted claim is true. This is proved in Lean.

**Complete**, for the proof format: every true claim `c · y ≤ d` on a box has such a tree. Split every
hidden neuron: each leaf is then a linear program with exact fractions, and linear programming duality
gives fractional multipliers. This argument is standard mathematics; it is not formalised in Englib.

**The search is not complete in practice.** The tree may need up to `2ⁿ` leaves for `n` unstable neurons,
and the solver rounds. The producer stops at `max_leaves` and says so. There is no way around this in
general: the question is NP-complete, even for very simple networks
([arXiv:2108.13179](https://arxiv.org/abs/2108.13179)).

**Measured** on trained networks. The larger ones ran on a shared virtual machine with varying load, so
read the times as orders of magnitude:

| Network | Input radius | Leaves | Search | Check | Proof | With linear programs |
|---|---|---|---|---|---|---|
| pump, 2 inputs, 2 × 4 | whole box | 4 | 0.1 s | 0.01 s | 0.3 kB | 4 leaves |
| 5 inputs, 2 × 50 | 0.03 | 4 | 0.1 s | 0.1 s | 0.2 kB | 4 leaves, 1.4 s |
| 5 inputs, 2 × 50 | 0.08 | 44 | 1 s | 0.2 s | 9 kB | 1533 leaves, 226 s |
| 5 inputs, 4 × 50 | 0.03 | 5 | 0.3 s | 0.3 s | 0.6 kB | 957 leaves, 375 s |
| 64 inputs (digits), 4 × 50 | 0.05 | 9 | 1.3 s | 0.6 s | 0.6 kB | 1215 leaves, 692 s |
| 64 inputs (digits), 4 × 50 | 0.12 | 2502 | 21 s | 9 s | 1.1 MB | no answer in 900 s |
| 64 inputs (digits), 4 × 200 | 0.05 | 9 | 3 s | 3 s | 0.6 kB | not tried |
| 64 inputs (digits), 6 × 256 | 0.03 | 9 | 8 s | 12 s | 0.6 kB | not tried |
| digits, residual convolutions, 1,792 neurons | 0.05 | 1 | 4 s | 9 s | 0.1 kB | dense networks only |

The leaves are those of all the proofs of a property (one proof for each other class, so 9 for the dense
networks on digits means that no neuron was split). The proof is what the certificate holds beside the network and the property. The two rows
of 200 and 256 neurons per layer ran on a machine with 16 processors, whose cores the checker uses all.

What to read in it:

- **Tighter ranges beat more splits.** 957 leaves became 5 on the same property, because each neuron starts from
  a better interval.
- **The cost of a check** is about one pass back through the network for each neuron of unknown sign. It grows
  with the cube of the width and the square of the depth. That is what limits the size now: 1,536 neurons in
  the last row and about 3,000 for a network trained for it (below), not millions.
- **Convolutions are cheaper.** Each neuron reads few others, so a pass back is short. On that residual network
  intervals prove none of eight images at any radius tried. Backward bounds prove seven at 0.05, all nine
  claims in one leaf, and the eighth is false: the search returns the changed image.
- **Rounding costs little, unless sums are in half precision.** The same 120 properties of five convolutional
  networks (8 images, three radii each; 10 are false), for the outputs as run, at the same cost of check:

  | Arithmetic | Proved | False | No proof |
  |---|---|---|---|
  | exact, or `binary32` | 110 | 10 | 0 |
  | sums in `binary32`, outputs in `binary16` | 109 | 10 | 1 |
  | sums in `binary32`, outputs in `bfloat16` | 102 | 10 | 8 |
  | everything in `binary16` | 30 | 10 | 80 |

  In the last row, a neuron adds up to hundreds of terms. In the worst order, the error may exceed the margin. The
  producer then says so at once.
- **Training for verifiability pays.** The 6 × 256 network was trained again with interval bounds in its loss. Its
  check at the same radius took 3 s instead of 12, as few neurons keep an unknown sign. Every property we tried
  on it was proved, one of them with 15,377 leaves, 244 s of search and 88 s of check; two of the six tried on the first network at radii 0.03 and 0.05 are false, and one got no
  answer in 300 s. Trained that way, 3 × 1024 neurons took about 37 s of search and 14 to 20 s of check for each
  of nine properties.
- **The difficulty grows with the radius.** At some point the splits multiply, for this method as for any other.

## 19 Slopes

For two inputs `x`, `y` of the box, write the change of an output as `Σ sⱼ (yⱼ − xⱼ)`. The numbers `sⱼ` are
**slopes of a chord**, not derivatives, so the corner of the ReLU needs no special care. The checker
carries an interval for each slope:

| Operation | The slope interval is |
|---|---|
| affine map | combined by the sign of each weight |
| ReLU on `[l, u]` | multiplied by 1 if `l ≥ 0`, by 0 if `u ≤ 0`, else by `[0, 1]` |
| sigmoid, tanh | multiplied by `[0, 1/4]`, by `[0, 1]` |
| sum of two nodes | added |
| max pooling | the least and greatest of the group |

Two theorems follow. **Trend**: if the interval of `sⱼ` is at least 0, the output does not fall when
input `j` rises. **Lipschitz**: `|f(y) − f(x)| ≤ Σ Lⱼ |yⱼ − xⱼ|` with `Lⱼ` the largest `|sⱼ|`.

This is a local bound, one number per input. Bounds of the Euclidean norm by semidefinite programming
([arXiv:1906.04893](https://arxiv.org/abs/1906.04893)) are tighter and are not here yet.

## 20 Floating point

**The model.** An operation with exact result `x` returns some `y` with

> `|y − x| ≤ u |x| + η`, as long as `|x|` is at most the largest number of the format.

<!-- from Englib/Core/Float/Error.lean -->
```lean
def Rounds (F : Fmt) (x y : ℚ) : Prop := |x| ≤ F.max → |y - x| ≤ F.u * |x| + F.eta
```

| Format | Bits kept | Relative error `u` | Largest number |
|---|---|---|---|
| binary32 | 24 | 2⁻²⁴ ≈ 6 × 10⁻⁸ | about 3 × 10³⁸ |
| binary16 | 11 | 2⁻¹¹ ≈ 5 × 10⁻⁴ | 65504 |
| bfloat16 | 8 | 2⁻⁸ ≈ 4 × 10⁻³ | about 3 × 10³⁸ |
| E4M3 | 4 | 2⁻⁴ ≈ 6 × 10⁻² | 448 |

`η` covers the tiny *subnormal* numbers. That rounding to nearest meets this model is itself a theorem
(`Float.rounds_roundRaw`), not an assumption.

**The order of the sums is free.** A library may add the terms of a row in any order, in blocks, on
several cores. The model of a sum, `TSum`, allows any tree over any permutation, so the bound holds for
every library and every number of threads. For `k` terms the error is at most
`((1 + u)^(k−1) − 1) Σ |tᵢ|`, plus the small term in `η`.

**The gap recursion.** Let `e` bound the distance between the values as run and the exact ones at the
input of a layer. For a row `w`, at its output:

> `g = (rounding error of the row) + Σ |wᵢ| eᵢ`.

ReLU does not increase a distance. If both values are surely negative, both become 0 and the gap
disappears. The factor `Σ |wᵢ|` explains the growth with depth.

**Mixed precision** uses separate formats for the products, the sums and the stored output. That is why
"bfloat16 with sums in binary32" fits our budget and pure bfloat16 does not.

**Smooth functions.** No standard fixes the accuracy of `exp` or `tanh` in a library. The certificate must
**declare** it, and the report repeats the assumption.

**From the gap to a claim.** If output `k` as run is within `G_k` of the exact one, then

> `c · y_run ≤ c · y + Σ |c_k| G_k`.

So to claim `c · y_run ≤ d`, prove the stricter `c · y ≤ d − Σ |c_k| G_k` on the exact network. That is
theorem `NeuralNet.Deployed.claims_of_near`, and all that `relu-deployed` adds to the checks it joins. The
same step serves integers.

**Errors carried back.** For graphs, `net-graph-deployed` does better than one gap at the end. Each output of an
operation, as run, is its exact result plus an error `e_j` with `|e_j| ≤ E_j`. In the backward pass of section 17,
a coefficient `A_j` arrives there, so the error costs at most

> `Σ |A_j| E_j`.

Each error counts for what it does to the *claim*, and those that come back through both branches of a residual
connection may cancel. Narrower ranges also give smaller errors. One theorem, `GraphProof.checkWith_sound`, covers
exact and rounded networks: exact arithmetic is the case `E = 0`.

## 21 Integers and equivalence

**Integers.** An 8-bit layer computes

> `q = clamp(lo, hi, z_out + R(m · (b + Σ wⱼ (xⱼ − z_in))))`

with `R` a rounding to an integer and `m` a fixed-point number. Everything is an integer or an exact
fraction, so there is no rounding model to trust. Each step keeps the order, so the least and greatest
values of the accumulator give the least and greatest outputs. The checker also shows that the 32-bit
accumulator cannot overflow, in any order of the sum.

The gap to the reference network adds four sources in each layer: quantised weights, the error carried
in, the rounding `R`, and saturation of the clamp.

**What to verify yourself**: that your runtime uses this formula. Some runtimes round twice. Then the
bound does not apply as it is.

**Two networks of one shape.** For a row `w₁` of the first network and `w₂` of the second:

> `w₂ · x₂ − w₁ · x₁ = (w₂ − w₁) · x₁ + w₂ · (x₂ − x₁)`.

The first part is the change of the weights, the second the difference carried in. A batch normalisation
fused into the layer before it is an exact identity, and the checker proves a gap of exactly 0.

## 22 Statistics

**Error rate.** Let `p` be the true error rate, and `X` the number of errors in `n` independent items. The
checker computes `P(X ≤ k)` at the claimed bound `pᵤ` as an exact fraction and requires it to be at most
the risk `α`. Then a theorem finishes: `P(X ≤ k)` **decreases** as `p` grows
(`Statistics.binomial_Iic_antitone`), so every `p ≥ pᵤ` is rejected too. The least such `pᵤ` is the
one-sided Clopper–Pearson bound. No normal approximation is used.

**Conformal coverage.** The proof is a counting argument, short enough to tell:

1. Put the `n` calibration scores and the new score together: `n + 1` numbers. At least `k` of them have
   fewer than `k` others strictly below them, even with ties.
2. If the items are **exchangeable** (their order carries no information), the new one is as likely as
   any other to be one of those `k`. So it is with probability at least `k / (n + 1)`.
3. If it is, its score is at most the threshold, the calibration score of rank `k`.
4. With `k = ⌈(n + 1)(1 − α)⌉` this gives at least `1 − α`.

For 200 items and `α = 5 %`: `k = ⌈190.95⌉ = 191`. The full theorem, for any probability space and any
threshold rule that leaves `k` scores at or below it, is `Statistics.exchangeable_coverage`.

---

# Lean

## 23 Reading Lean

You do not need Lean to use the checks. You need a little to read what they promise.

| You see | It means |
|---|---|
| `x : ℚ` | `x` is a fraction (`Rat` in programs, `ℚ` in theorems: the same type) |
| `List ℚ`, `Array ℚ` | a list, an array of fractions |
| `structure Layer where …` | a record with named fields |
| `inductive PTree where \| leaf … \| split …` | a type with several shapes, here a tree |
| `def f (x : A) : B := …` | a function from `A` to `B`; it can be run |
| `\| [] => … \| L :: Ls => …` | one case for the empty list, one for "first element, then the rest" |
| `Prop` | a statement, true or false |
| `Bool` | a computed answer, `true` or `false` |
| `theorem name (h : P) : Q := …` | from a proof `h` of `P`, a proof of `Q` |
| `{x : List ℚ}` | an argument that Lean finds by itself |
| `∀ x, …`, `∃ x, …`, `¬`, `∧`, `∨`, `→` | for all, exists, not, and, or, implies |
| `P.1`, `P.2` | the two parts of a pair, or of an "and" |
| `by …` | a proof written as a list of steps, the *tactics* |
| `#guard e` | fail the build unless `e` computes to `true` |

**The key idea: `Bool` and `Prop`.** The checker is a function that returns a `Bool`. The claim is a `Prop`.
A **soundness theorem** joins them. Here is the one of the proof trees, as it stands in the library:

<!-- from Englib/Core/NeuralNet/Farkas.lean -->
```lean
theorem sound {t : PTree} (h : check (prep Q) t = true) {x : List ℚ}
    (hx : InBox Q.lo Q.hi x) : dot Q.c (eval Q.net x) ≤ Q.d
```

Read it aloud: "for any tree `t`, if the check of the query `Q` with `t` gives `true`, then for any `x` in
the box, `c · output ≤ d`." The names `h` and `hx` are the two hypotheses.

**The box.** A definition by cases on three lists at once. The last line refuses unequal lengths:

<!-- from Englib/Core/NeuralNet/Defs.lean -->
```lean
/-- `x` lies in the box `[l, u]`: same lengths and `l ≤ x ≤ u` componentwise. -/
def InBox : List Rat → List Rat → List Rat → Prop
  | [], [], [] => True
  | l :: ls, u :: us, x :: xs => l ≤ x ∧ x ≤ u ∧ InBox ls us xs
  | _, _, _ => False
```

**A real proof.** Interval propagation is right, in five lines:

<!-- from Englib/Core/NeuralNet.lean -->
```lean
/-- **Every input in the box gives an output in the propagated box.** -/
theorem eval_mem_bounds : ∀ (net : List Layer) {l u x : List ℚ}, InBox l u x →
    InBox (bounds net l u).1 (bounds net l u).2 (eval net x)
  | [], _, _, _, h => h
  | [L], _, _, _, h => affine_mem L h
  | L :: L' :: Ls, _, _, _, h => eval_mem_bounds (L' :: Ls) (relu_mem (affine_mem L h))
```

This is an induction written as a recursive function. No layer: the hypothesis `h` is the answer. One
layer: use the lemma `affine_mem`. More layers: apply `affine_mem`, then `relu_mem`, then the theorem
itself to the shorter network.

**One level down**, the fact about a row, `dotLo ≤ w · x ≤ dotHi`, has a proof with tactics:

<!-- from Englib/Core/NeuralNet.lean -->
```lean
    obtain ⟨ih1, ih2⟩ := dot_mem ws ls us xs h
    have hdot : dot (w :: ws) (x :: xs) = w * x + dot ws xs := by simp [dot]
    simp only [dotLo, dotHi, hdot]
    split_ifs with hw
    · constructor <;> nlinarith
    · constructor <;> nlinarith
```

| Tactic | What it does |
|---|---|
| `obtain ⟨a, b⟩ := …` | takes an "and" apart and names the pieces |
| `have h : P := …` | proves a small fact and keeps it |
| `simp`, `simp only [f]` | simplifies, by unfolding the names given |
| `split_ifs with hw` | one goal for `0 ≤ w`, one for the contrary |
| `constructor <;> t` | splits an "and" in two and applies `t` to both |
| `linarith`, `nlinarith` | closes goals of linear (nearly linear) inequalities |
| `exact e`, `intro x`, `omega` | gives the proof; takes "for all `x`"; integer arithmetic |

**Two files for each check.** `Defs.lean` holds what the checker runs, with no large library, so the
program is small. The theorems are in the file next to it. That is the reason for `module` and
`public import` at the top of the files.

**Proofs inside data.** A `VerifiedReluBounds` is a record whose last field, `ok`, is a *proof* that the
check passed. A value of this type cannot be built without it. That is what the checker returns.

## 24 A theorem from end to end

The toy network, with nothing left out. This file is
[`Tests/MLGuide.lean`](../Tests/MLGuide.lean), and the project's tests check it.

```lean
/-- y = max(0, x₁ + x₂) + max(0, x₁ − x₂). -/
def toy : List Layer :=
  [⟨[[1, 1], [1, -1]], [0, 0]⟩,   -- z₁ = x₁ + x₂ and z₂ = x₁ − x₂, then ReLU
   ⟨[[1, 1]], [0]⟩]               -- y = a₁ + a₂

#guard eval toy [1, 1 / 2] = [2]                    -- run the network at one input
#guard bounds toy [-1, -1] [1, 1] = ([0], [4])      -- interval propagation over the box
```

**Intervals**: `y ≤ 4` for every input. `decide +kernel` asks Lean's kernel to compute that the box found
lies in the box claimed:

```lean
/-- Every input of the box gives an output between 0 and 4. -/
theorem toy_le_four {x : List ℚ} (hx : InBox [-1, -1] [1, 1] x) :
    InBox [0] [4] (eval toy x) :=
  InBox.mono (by decide +kernel) (eval_mem_bounds toy hx)
```

**The tree** of section 17. An entry `(kind, ℓ, j, m)` names a fact by its kind, layer and neuron, with its
multiplier `m`. The key `(1, 0)` is `z₁`, `(1, 1)` is `z₂`:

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

**The theorem**: `y ≤ 2` for every input.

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

`#print axioms toy_le_two` lists what the theorem rests on: `propext`, `Classical.choice` and `Quot.sound`,
the three standard axioms of Lean. Nothing else.

**Two ways to trust a check.** This matters in a discussion, so be precise:

| | Everyday: `englib-check` | Strictest: inside Lean |
|---|---|---|
| Who computes the check | the compiled program | Lean's kernel, or a proof it checks |
| You also trust | Lean's compiler and runtime, the JSON reader | the kernel only |
| Pump proof (4 leaves) | about 0.01 s | about 20 s |
| Use it for | daily work, large proofs | a small, critical claim |

## 25 Map of the theorems

All names are in the namespace `Englib`. "Certificate" theorems take a verified certificate; "core"
theorems are the mathematics below.

| Check | Certificate theorem | Core theorem |
|---|---|---|
| `relu-bounds` | `Cert.VerifiedReluBounds.mem` | `NeuralNet.eval_mem_bounds`, `eval_mem_of_cells` |
| `relu-proof` | `Cert.VerifiedReluProof.holds`, `holds_any`, `unsafe_empty` | `NeuralNet.Farkas.sound_all`, `sound_any`; `reluConst_le`, `backFrom_le` |
| `vnnlib-proof` | `Cert.VerifiedVnnlib.unsat` | `NeuralNet.Vnnlib.unsat_sound` |
| `net-graph-bounds` | `Cert.VerifiedGraphNet.mem` | `NeuralNet.gEval_mem_gBounds` |
| `net-graph-proof` | `Cert.VerifiedGraphProof.holds`, `holds_any` | `NeuralNet.GraphProof.sound_all`, `goBack_le` |
| `net-graph-deployed` | `Cert.VerifiedGraphDeployed.holds`, `holds_any` | `NeuralNet.GraphProof.soundF_all`, `run_float` |
| `neural-loop` | `Cert.VerifiedNeuralLoop.stays`, `limits_hold` | `Control.NeuralLoop.step_mem`, `gEval_ops` |
| `net-graph-slopes` | `Cert.VerifiedSlopes.lipschitz`, `monotone` | `NeuralNet.gEval_slope` |
| `relu-float-bounds` | `Cert.VerifiedReluFloat.mem` | `NeuralNet.evalF_mem_boundsF` |
| `net-graph-float-bounds` | `Cert.VerifiedGraphFloat.mem` | `NeuralNet.gEvalF_mem_gBoundsF` |
| `relu-float-gap` | `Cert.VerifiedReluFloatGap.near` | `NeuralNet.evalF_near_gapsT` |
| `quantized-net-bounds` | `Cert.VerifiedQuantNet.mem`, `acc` | `NeuralNet.qEval_mem_qBounds`, `acc_le` |
| `quantized-net-gap` | `Cert.VerifiedQuantGap.near`, `acc` | `NeuralNet.qgGaps_near` |
| `relu-deployed` | `Cert.VerifiedReluDeployed.holds`, `holds_any` | `NeuralNet.Deployed.claims_of_near`, `any_of_near` |
| `relu-equivalence` | `Cert.VerifiedReluEquivalence.near` | `NeuralNet.eval_near_gapsE` |
| `error-rate-bound` | `Cert.VerifiedErrorRateBound.rejects` | `Statistics.binomial_Iic_le_of_le` |
| `smoothing-radius` | `Cert.VerifiedSmoothing.needs`, `rejects` | `Smoothing.stdGaussian_shift_ge`, `half_lt_prob` |
| `conformal-coverage` | `Cert.VerifiedConformalCoverage.coverage` | `Statistics.exchangeable_coverage` |

**The definitions worth reading** before you rely on a theorem. If these say what you mean, the rest is
checked by the computer:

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

# Discuss

## 26 Limits

**Size.** One to two thousand ReLU neurons for proof trees (three thousand in networks trained for it). Interval checks go
further: their cost grows with the number of weights. Vision models of industrial size are out of
reach for proofs; randomized smoothing gives them a radius, at a confidence. Language models are out of reach.

**Tightness.** Interval bounds widen with depth. Backward bounds do much better, but in `net-graph-proof` the
softmax is known by its range only. In integers, only dense networks are covered.

**Architectures.** No attention, no recurrent cells, no trees or boosted ensembles, no Gaussian
processes.

**Input sets.** Boxes, and for `relu-proof` boxes cut by linear constraints. No Euclidean balls, rotations
or "natural-looking images". A box around an image holds much that is not an image.

**The device.** The models of rounding are stated and precise. That your runtime follows them is for you to
verify. So is the rounding of the input itself, before the network reads it.

**What is trusted but not proved**: the reader of JSON, the reader of VNN-LIB text, the ONNX reader (Python),
Lean's compiler and runtime when you use the native program.

**Joining results.** Covering a range with several boxes, or adding the gaps of several steps, is a short
argument of yours. No certificate writes it down.

**Statistics.** The sample must be fair and unused before. No drift detection. Several claims from the same
test set need the risk divided among them.

**Meaning.** The question may be the wrong one. A proof of the wrong property is still a proof.

## 27 Questions researchers ask

### About the claims

**What exactly is verified: the network, or a model of it?**
A model: the weights in the certificate, in exact arithmetic. The gap checks then bound the distance to
the network as run in a stated floating-point or integer arithmetic.

**Is this better than testing?**
It answers another question. Testing finds faults and measures behaviour on realistic inputs. A proof
excludes faults on a set, realistic or not. Use both.

**Isn't robustness in a small box around each input artificial?**
Often, yes. Low-dimensional engineering problems are different: the box "every flow, vibration up to
3 mm/s" is the real operating range, and the property is a requirement.

**Do you prove that the network is accurate?**
No. `error-rate-bound` gives a confidence bound from data. Accuracy against physics is a validation question.

**What if the specification is wrong?**
Then the proof is of no use. That is why the certificate holds the claim in readable form, and why the
guide lists the definitions to read.

### About the method

**Is it complete?**
The proof format is, for linear claims on ReLU networks over boxes (section 18; the argument is not
formalised). The search is not: it can stop without an answer, and says so.

**How does it compare with α,β-CROWN and other verifiers?**
The method is the same family: backward linear bounds, with branch and bound
([arXiv:2103.06624](https://arxiv.org/abs/2103.06624)). They run it on GPUs, on convolutional networks and much
larger ones, and their answer rests on a large floating-point program. Englib computes each bound again in exact
arithmetic, in a small checker that is proved correct. Its own search runs on a processor and is simpler. The two
should meet: the slopes and splits that such a verifier finds are exactly the evidence that our checker reads.

**How does it compare with TorchLean?**
[TorchLean](https://arxiv.org/abs/2602.22631) is the closest project: neural networks in Lean 4, with a style
like PyTorch. It is much broader. It covers training, proved automatic differentiation, attention, an
executable model of binary32, interval and CROWN bounds, certificates for α,β-CROWN bounds, physics-informed
networks and controllers. Its aim is one meaning shared by the program that trains and the one that is
analysed. Englib is narrower and goes deeper in other places: exact fractions throughout, trees of splits with their
slopes or multipliers, the VNN-LIB text read by the checker itself (there, a Python step extracts the property), any
order of the sums, 8-bit integers, claims on data, and a small program that runs without Lean. According to its
paper, its competition benchmarks are checked with ordinary binary64 numbers at run time, and matching the
hardware is a stated assumption. We have read the paper, not tested the code. The two could share
certificates.

**Why not mixed-integer programming?**
It is an excellent search method ([arXiv:1711.07356](https://arxiv.org/abs/1711.07356)). Its solvers use
floating point with tolerances, so their answer needs a certificate too. A tree of splits with slopes or
multipliers is one.

**Do you use bound propagation (CROWN) or Farkas multipliers?**
Both. They are two ways to write a dual solution of the same relaxation
([arXiv:1902.08722](https://arxiv.org/abs/1902.08722)). Backward bounds are the default: small files and a fast
check. Multipliers remain for claims that hold with equality and for input sets cut by constraints. One tree
may mix them.

**What do you trust in a backward bound?**
Not the slopes: any slope gives a true bound. The checker computes the bound itself, in fractions, and the
theorem covers that computation, including the rounding of the slopes to short numbers.

**Do you verify the training?**
No. Training only has to produce weights. Training *for* verifiability
([arXiv:1711.00851](https://arxiv.org/abs/1711.00851)) helps a lot, as it gives networks with few unstable
neurons.

**Why exact fractions? Isn't it slow?**
It removes a whole class of doubt: there is no tolerance to discuss. Long fractions are the main cost. So the
checker keeps its numbers short in ways that stay sound: slopes are rounded to 40 bits (any slope is valid),
ranges and gaps are rounded outward, and long sums are done in integers.

**Is the checker faster than the search?**
They are close. A backward bound leaves the arithmetic to the checker, so checking repeats the last step of the
search, exactly. What it saves is the search itself: all the splits and slopes that were tried and dropped.

**Could a proof exploit a numerical error of your solver?**
No. The search only suggests splits, slopes or multipliers. The checker recomputes each leaf with fractions.

### About floating point

**Is your float model real IEEE 754?**
It is an error model that contains it. For rounding to nearest in the binary formats, the project proves that
the model holds. It allows more behaviours than any one machine, so its bounds hold for all of them.

**Which summation order do you assume?**
None. Any order, any grouping, with or without fused multiply-add.

**What about flush-to-zero, fast-math or approximate hardware?**
Flushing subnormal numbers: covered if you declare it. Reordering of sums: covered. Approximate reciprocals or
other substitutes: not covered.

**Why is the bfloat16 bound so much worse than what I measure?**
The bound assumes that all roundings push the same way, in every layer. Real errors partly cancel. For our
network the proof says 1.44; that is a guarantee, not a forecast.

**What about GPUs that change results from run to run?**
Changes from summation order are inside the model. That is one of its aims.

### About statistics

**Is 95 % confidence the probability that the claim is true?**
No. It is a property of the procedure: applied again and again, it gives a wrong bound at most 5 % of the time.

**Why Clopper–Pearson? It is conservative.**
Because it holds at every sample size, and exact fractions make it easy to check.

**Is conformal coverage conditional on the input?**
No. It is an average over inputs. Coverage can be poor in one region and high in another. Calibrate per group if
that matters.

**What if the data drift?**
Exchangeability fails, and with it the guarantee. The checker lists this as evidence that you must supply.

**Why no randomized smoothing?**
It scales to large networks ([arXiv:1902.02918](https://arxiv.org/abs/1902.02918)) and fits this approach: a
binomial bound, then a formula for the radius. It is on the roadmap.

### About Lean and trust

**What is the trusted base?**
With the native program: Lean's kernel for the theorems, Lean's compiler and runtime for the run, the JSON
reader, and the definitions being the ones you mean. Inside Lean: the kernel and the definitions. The kernel is not
alone: every week, four independent proof checkers (`lean4lean`, `nanoda`, `con-leche`, `con-ron`) check all
of Englib and the parts of Mathlib that it uses, about 470,000 declarations
([workflow](https://github.com/englib-community/Englib/actions/workflows/proof-checkers.yml)).

**Do you use `sorry` or `native_decide`?**
No. Continuous integration checks that every declaration depends only on the three standard axioms.

**What if the soundness theorem has a wrong statement?**
That is the right worry. A proof cannot protect against a bad definition. The definitions are short on
purpose, and the tests include false claims that must be refused.

**Why Lean and not Coq/Rocq or Isabelle?**
Lean is a proof assistant and an ordinary compiled language at once, so the function in the theorem is the
function that runs. Mathlib brings the probability theory. Mature work on floating point exists in the other
systems.

**Can I use a certificate without Lean?**
Yes. The checker is a stand-alone program for Linux, macOS and Windows, with packages for several languages.
The JSON format is documented, so you can also write a second checker.

**What does the proof cover that a careful C++ checker would not?**
The link between code and mathematics. A C++ checker may be right; here, that is a theorem.

### About use

**Can this go into a safety case?**
As evidence for a precise claim, yes. It does not replace the argument around it. See
[`assurance-case`](kinds/assurance-case.md) for a way to structure one.

**How do I know that the deployed weights are the ones in the certificate?**
The report has the SHA-256 of the certificate, and weights can be read from array files named by their hash.
Comparing with the device is a step of your release process.

**My claim is refused. What now?**
In this order: look for a counterexample with `relu_proof_certificate`; split the box; use a proof tree in place
of intervals; leave some margin in the claim; make the network smaller, or retrain it to be easier to verify.

## 28 Perspectives

**What we learned from other verifiers.** Englib reads the case trees that a verifier writes in the
APTP text format ([Duong and Nguyen](https://roars.dev/pubs/duong2025generating.pdf)) and uses them to guide its
own search. We tried it with the public verifier NeuralSAT. The certificates were accepted, but the help was
small: 13 % fewer leaves with its neuron splits, more leaves with its input splits
([details](vnnlib.md#proofs-from-other-verifiers)). The lesson is worth knowing. Such a file says *where* the
verifier split, not *why* each case is closed. NeuralSAT had proved many of these properties without any split,
by tighter bounds. That is what led to the backward bounds of section 17.

**Next on the [roadmap](roadmap.md#machine-learning)**, in order:

1. VNN-LIB files for graphs, and lines for the softmax and for products;
2. conformal risk control ([arXiv:2208.02814](https://arxiv.org/abs/2208.02814));
3. equivalence of networks of different shapes; exact identities of exporters;
4. semidefinite Lipschitz bounds; closed loops with a nonlinear plant; learned Lyapunov functions;
5. error bounds for physics-informed networks; transformers.

**Project ideas**, from small to large:

| Idea | What it needs |
|---|---|
| Prove the operating range of your own surrogate model | sections 5, 6 and 9 |
| A new activation for graphs (GELU, SiLU) | bounds and slopes on an interval |
| Write our leaves directly from a GPU verifier | a Python producer; no Lean change |
| Formalise the completeness argument | linear programming duality over `ℚ` |
| Closed loop: a network that controls a tank level | a linear model of the tank, and section 12 |

The [beginner's guide](beginners-guide.md) and [methods](methods.md) say how to start.

## 29 Glossary

| Word | Meaning |
|---|---|
| **Activation pattern** | which ReLUs are on and which are off |
| **Adversarial example** | a small change of the input that changes the answer |
| **Box** | a lower and an upper bound for each input |
| **Backward bound** | a bound found by going from the output to the inputs, section 17 |
| **Branch and bound** | split into cases, bound each, repeat |
| **Certificate** | a file with a claim and the evidence to check it |
| **Complete** | able to prove every true claim of a class |
| **Exchangeable** | the order of the items carries no information |
| **Farkas multipliers** | numbers that combine known facts into the claim |
| **Gap** | bound on the distance between two versions of a network at the same input |
| **IBP** | interval bound propagation, section 15 |
| **Kernel** | the small part of Lean that checks every proof |
| **Lipschitz bound** | limit on the change of the output per change of the input |
| **Margin** | difference between two scores; its sign is the decision |
| **Relaxation** | an easier, larger problem whose answer still bounds the true one |
| **Sound** | never accepts a false claim |
| **Unstable neuron** | a neuron whose `z` may have either sign on the box |
| **`unsat`** | no counterexample exists |

## 30 References

All are free to read.

| Topic | Work |
|---|---|
| Adversarial examples | Szegedy et al., [arXiv:1312.6199](https://arxiv.org/abs/1312.6199) |
| Convex relaxation and training | Wong and Kolter, [arXiv:1711.00851](https://arxiv.org/abs/1711.00851) |
| Mixed-integer verification | Tjeng, Xiao and Tedrake, [arXiv:1711.07356](https://arxiv.org/abs/1711.07356) |
| Linear bound propagation (CROWN) | Zhang et al., [arXiv:1811.00866](https://arxiv.org/abs/1811.00866) |
| Limits of single-neuron relaxations | Salman et al., [arXiv:1902.08722](https://arxiv.org/abs/1902.08722) |
| Randomized smoothing | Cohen, Rosenfeld and Kolter, [arXiv:1902.02918](https://arxiv.org/abs/1902.02918) |
| Semidefinite Lipschitz bounds | Fazlyab et al., [arXiv:1906.04893](https://arxiv.org/abs/1906.04893) |
| Networks suited to intervals | Baader, Mirman and Vechev, [arXiv:1909.13846](https://arxiv.org/abs/1909.13846) |
| Attacks on verifiers by rounding | Jia and Rinard, [arXiv:2003.03021](https://arxiv.org/abs/2003.03021) |
| Branch and bound on GPUs (β-CROWN) | Wang et al., [arXiv:2103.06624](https://arxiv.org/abs/2103.06624) |
| Conformal prediction, introduction | Angelopoulos and Bates, [arXiv:2107.07511](https://arxiv.org/abs/2107.07511) |
| Neural networks in Lean (TorchLean) | [arXiv:2602.22631](https://arxiv.org/abs/2602.22631) |
| Verified in theory, unsound when deployed | Szász, Bánhelyi and Jelasity, [arXiv:2506.01054](https://arxiv.org/abs/2506.01054) |
| NP-completeness | Sälzer and Lange, [arXiv:2108.13179](https://arxiv.org/abs/2108.13179) |
| Conformal risk control | Angelopoulos et al., [arXiv:2208.02814](https://arxiv.org/abs/2208.02814) |
| Verification competition | Brix et al., [arXiv:2301.05815](https://arxiv.org/abs/2301.05815) |

Inside the project: [roadmap](roadmap.md) · [certificate format](certificate-format.md) ·
[architecture](architecture.md) · [VNN-LIB properties](vnnlib.md) ·
[slides on machine learning](https://englib-community.github.io/Englib/slides/ml-validation.html)
