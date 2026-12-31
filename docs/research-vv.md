# Englib for research simulation: verification and validation

Your simulation gives a number, and others will build on it: a paper, a design, an answer to an authority. Why should
they believe it? *Verification and validation* (V&V) is the usual way to answer.

This page is for researchers who write or use simulation programs: flow, structures, coupled problems, machine learning,
the heart. You need no Lean. All data in the examples are invented.

![From reality to the number of a simulation, and the question at each step](figures/simulation.svg)

* **Code verification**: does the program solve its equations correctly?
* **Solution verification**: how large is the numerical error of this result?
* **Validation**: do the equations describe reality well enough? This needs experiments.
* **Uncertainty quantification**: what do the inputs that we do not know well do to the result?

Englib turns each step into a **certificate**: a small file with a claim and its numbers. A checker, whose rules are
proved in Lean, accepts it or says what is wrong. Nobody has to trust your program. The file can go with a paper, or be
checked again at every change of the code.

[A study from start to end](#a-study-from-start-to-end) ·
[The V&V steps and their certificates](#the-vv-steps-and-their-certificates) ·
[Few tests](#few-tests-which-ones-and-what-they-show) ·
[Computational fluid dynamics and multiphysics](#computational-fluid-dynamics-and-multiphysics) ·
[Machine learning surrogates](#machine-learning-surrogates) · [Cardiac simulation](#cardiac-simulation) ·
[In a research workflow](#using-certificates-in-a-research-workflow) · [Limits](#limits)

**Slides** on this subject: [on the web](https://englib-community.github.io/Englib/slides/research-vv.html) and as a
[PDF](https://englib-community.github.io/Englib/slides/research-vv.pdf).

## A study from start to end

A program calculates the pressure drop of a flow through a bend, in kPa. Install Englib as in
[daily usage](daily-usage.md#install).

**1. Does the program solve its equations correctly?** Take a problem with a known exact solution, and run it on finer and
finer meshes. The method has *order 2*: with a mesh twice as fine, the error should become four times smaller.

```python
import englib
from englib_cert import (grid_convergence_certificate, order_of_accuracy_certificate,
                         validation_comparison_certificate)

def order(errors):
    levels = list(zip(["0.4", "0.2", "0.1", "0.05"], errors))      # (mesh size, error)
    return englib.require(order_of_accuracy_certificate(
        levels=levels, formal_order=2, tolerance="0.1"), strict=False)

print(order(["0.162", "0.0408", "0.01022", "0.002557"]))
print(order(["0.162", "0.0790", "0.0391", "0.0194"]))              # a program with a mistake
```

```text
PROVED  order-of-accuracy: observed order ≈ 1.999 on the two finest meshes, formal 2 ± 0.1
NOT PROVED  order-of-accuracy: observed order on the two finest meshes ≈ 1.011, not within 0.1 of the formal order 2. A mismatch points to a coding mistake, a mistake in the exact solution, or meshes outside the asymptotic range
```

The second program gets better with each mesh, so its mistake is easy to miss. But it has order 1, not 2.

**2. How large is the numerical error of this result?** Now the real case, where nobody knows the exact answer. Three
meshes, the finest first:

```python
study = englib.require(grid_convergence_certificate(
    solutions=["12.42", "12.30", "11.84"], refinement_ratio=2, formal_order=2))
print(study.summary)
```

```text
three meshes: observed order ≈ 1.939: observed and formal orders agree within 10%, p = p_f, factor of safety 1.25, Richardson estimate 12.46; U = 0.05
```

`U` is the *numerical uncertainty* of the result on the finest mesh. This is an estimate by a published rule, not a proved
limit of the error: the checker proves that the rule was followed.

**3. How wrong can the model be?** One experiment gives 12.9 kPa. The difference to the simulation is not the whole answer:
the mesh, the inputs and the measurement have uncertainties too.

```python
def model_error(limit):
    return englib.require(validation_comparison_certificate(
        simulation="12.42", data="12.9", u_num="0.05", u_input="0.2", u_data="0.15",
        max_model_error=limit), strict=False)

print(model_error("1.0"))
print(model_error("0.5"))
```

```text
PROVED  validation-comparison: E = S − D = -0.48, U_val ≈ 0.300000, U_val + |E| ≤ 1; case 2*: the model error is within the noise of the exercise
NOT PROVED  validation-comparison: model error bound: U_val + |E| ≈ 0.780000 (U_val ≈ 0.300000, E = -0.48), above maxModelError = 0.5; the comparison error is too large for the requirement
```

So this experiment supports the claim "the model is wrong by at most 1.0 kPa **in this case**", and it does not support
0.5 kPa. The claim is as sure as the uncertainties that you gave, usually about 95 %. "Case 2\*" is a name of the rule: the
difference is less than seven times the uncertainty, so it does not measure the error of the model itself. The page
[`validation-comparison`](kinds/validation-comparison.md) gives the rule and its source.

**4. And in the other cases?** One experiment says nothing about other speeds, unless you know something about how the
error changes: see [few tests](#few-tests-which-ones-and-what-they-show).

**5. Give the evidence to the reader**: `study.save("mesh-study.json")`. Anyone checks it with
`englib-check mesh-study.json`, without your program.

## The V&V steps and their certificates

| Step | Question | Kind | Example |
|---|---|---|---|
| Code verification | Does the code reach its formal order of accuracy on refined meshes? | [`order-of-accuracy`](kinds/order-of-accuracy.md) | `examples/python/mesh_study.py` |
| Code verification, cardiac | Does a cardiac electrophysiology solver converge to the exact solution of an FDA test problem? | [`cardiac-ep-convergence`](kinds/cardiac-ep-convergence.md) | `examples/python/cardiac_verification.py` |
| Code verification, cardiac | Does a bidomain solver with a bath converge in `V` and in the extracellular potential? | [`cardiac-bath-convergence`](kinds/cardiac-bath-convergence.md) | `examples/python/cardiac_bath_verification.py` |
| Code verification, cardiac | Does a material routine give the stress of the Guccione law of myocardium? | [`guccione-stress`](kinds/guccione-stress.md) | `examples/python/guccione_material_test.py` |
| Quantities of interest | Are the activation times, action potential durations and conduction velocities read off the traces right? | [`activation-times`](kinds/activation-times.md) | `examples/python/cardiac_activation.py` |
| Code verification | Does my cardiac code run the N-version benchmark as defined, and is its activation time at P8 converged? | [`niederer-benchmark`](kinds/niederer-benchmark.md) | `examples/python/niederer_benchmark.py` |
| Solution verification | Is the mesh fine enough for every case of a cohort, not only the one studied? | [`cohort-convergence`](kinds/cohort-convergence.md) | `examples/python/cardiac_cohort_mesh_study.py` |
| Solution verification | How large is the discretization error of a result (the grid convergence index)? | [`grid-convergence`](kinds/grid-convergence.md) | `examples/python/mesh_study.py`, `cardiac_published_studies.py` |
| Solution verification | Is a solver's answer to `K u = f`, or an ODE trajectory, within a proved distance of the exact one? | [`linear-system`](kinds/linear-system.md), [`sparse-system`](kinds/sparse-system.md), [`trajectory`](kinds/trajectory.md) | [examples by problem](examples-by-problem.md) |
| Stability | Does an explicit step keep the solution bounded (CFL)? | [`upwind-courant`](kinds/upwind-courant.md) | |
| Code verification | Is the source term of my manufactured solution right? | [`manufactured-solution`](kinds/manufactured-solution.md) | `examples/python/manufactured_solution.py` |
| Solution verification | How far is a finite element solution from every exact one, as a proved limit? | [`elastic-tri-error`](kinds/elastic-tri-error.md), [`elastic-brick-error`](kinds/elastic-brick-error.md), [`plate-error`](kinds/plate-error.md), [`bar-error`](kinds/bar-error.md) | [examples by problem](examples-by-problem.md#how-wrong-can-a-computer-model-be) |
| Validation | What do a few tests show about every condition of use? | [`few-tests-validation`](kinds/few-tests-validation.md) | `examples/python/few_tests.py` |
| Validation | How far are the model's predictions from measured data? | [`area-metric`](kinds/area-metric.md) | `examples/python/cardiac_verification.py` |
| Validation | Is the model error, seen through one experiment with its uncertainties, within a bound (ASME V&V 20)? | [`validation-comparison`](kinds/validation-comparison.md) | `examples/python/validation_comparison.py` |
| Validation | Does a simulated map (activation times, APD) agree with the measured one at the same sites, by RMS error and correlation? | [`paired-comparison`](kinds/paired-comparison.md) | `examples/python/cardiac_map_validation.py` |
| The whole prediction | Is the real quantity within its limit, with the errors of the mesh, the inputs and the model all counted? | [`prediction`](kinds/prediction.md) | `examples/python/heated_plate.py` |
| Uncertainty | How uncertain is a result computed from measured inputs? | [`measurement-uncertainty`](kinds/measurement-uncertainty.md) | |
| Machine learning | Does a neural network surrogate stay within bounds for every input of a range, inside its training range? | [`relu-bounds`](kinds/relu-bounds.md) | `examples/python/surrogate_bounds.py` |
| Credibility | Is each element of the effort as mature as the project requires? | [`pcmm`](kinds/pcmm.md) | `examples/python/cardiac_verification.py` |
| Credibility | Does each factor of a NASA-STD-7009B assessment reach its threshold? | [`nasa-credibility`](kinds/nasa-credibility.md) | `examples/python/validation_comparison.py` |
| Credibility | Is a credibility plan consistent with its model risk (FDA 2023 guidance, after ASME V&V 40)? | [`risk-informed-credibility`](kinds/risk-informed-credibility.md) | `examples/python/cardiac_credibility_plan.py` |

Every model in Englib that was validated against tests also refuses to be used outside their
range (`Core.Validity`): the same principle applies to a network and its training data.

## Few tests: which ones, and what they show

Experiments are expensive. Three checks help to plan them, *before* you make them, and to use them well:

- [`design-of-experiments`](kinds/design-of-experiments.md): which effects can this plan of tests estimate, how precisely,
  and which ones does it confuse with each other?
- [`optimal-design`](kinds/optimal-design.md): how far is the plan from the best one for a given linear model?
- [`few-tests-validation`](kinds/few-tests-validation.md): if the error of the model changes at most so fast with each
  input, the tests give a limit of the error for **every** condition in a range. You must justify the greatest slope: the
  tests can contradict it, but they cannot prove it. If the tests are not enough, `englib.few_tests` says which next test
  helps most.

[Section 17 of the civil engineering guide](civil-engineering.md#17-a-model-and-a-few-real-tests) shows a complete case with
a drawing. These three checks, and `manufactured-solution`, need release 0.9.5 or later.

## Computational fluid dynamics and multiphysics

A typical study runs the same case on three or four meshes refined by a constant factor. The
`grid-convergence` checker applies the rule `gci-v1`: it decides
whether the observed order agrees with the formal one, picks the factor of safety (1.25 or 3)
and checks that your stated numerical uncertainty is at least the grid convergence index,
exactly, with the real logarithm and power of the formulas proved in Lean. Oscillating results
are refused, because no order can be observed. The same holds for any coupled problem: the
certificate is about one scalar result and its meshes, whatever the physics.

To compare with an experiment, `validation-comparison` follows the approach of ASME V&V
20-2009: the comparison error `E = S − D`, the validation uncertainty from the numerical
(for example the GCI), input and experimental uncertainties, and the bound `U_val + |E|` on the
model error. When `U_val` alone exceeds the requirement, the report says the experiment, not
the model, is the problem.

For code verification, the method of manufactured solutions or an exact solution gives the
errors; `order-of-accuracy` checks the observed order on the two finest meshes and reminds you
that four meshes are recommended.

## Machine learning surrogates

A trained network often replaces a slow simulation. Two questions are different:

- **Is the network a good model?** Compare its predictions with data that it has not seen: `area-metric`,
  `paired-comparison`, or [`error-rate-bound`](kinds/error-rate-bound.md) for right and wrong answers.
- **What does the network do between the data?** A proof can cover *every* input of a range: its output stays within
  limits, or rises when an input rises. `relu-bounds` is the simplest of these checks. It also refuses a range outside the
  one of the training data.

Networks with convolutions, tanh or sigmoid, the rounding of the device, and calibrated predictions have their own
checks. [Section 24 of the machine-learning guide](machine-learning.md#24-choose-the-right-check) helps you to choose.

## Cardiac simulation

The U.S. Food and Drug Administration publishes test problems with exact solutions for cardiac
electrophysiology software (FDA/CDRH, *Verification Test Problems Cardiac Electrophysiology
Modeling Software*, 2023, after Pathmanathan and Gray, 2014). Englib proves in Lean that the
published solutions satisfy the monodomain and bidomain equations, the cell model, the boundary
and initial conditions, in any dimension (`Englib/Biomedical/CardiacTestProblems.lean`). The
`cardiac-ep-convergence` checker then takes the transmembrane voltage computed by your solver on
several grids, computes the exact solution itself with proved bounds, and checks the order of
convergence. In the example, a solver with a first-order boundary condition, a classic mistake,
is caught.

The bidomain problems with a bath (Section 3.3 of the FDA document) are proved too: the
voltage, the extracellular potential in tissue and bath, continuity and current balance at the
interfaces, the flux condition and the ground. The `cardiac-bath-convergence` checker compares
both `V` in the tissue and the extracellular potential everywhere, grounded or up to a constant;
in the example, a solver that puts its unknowns at whole cells instead of half cells at the
interface converges at order 0.7 and is refused.

For cardiac mechanics, the Guccione law of passive myocardium of the benchmark of Land et al.
(Proc. R. Soc. A, 2015) is proved: its stress is `C e^Q B_ij E_ij`. The `guccione-stress`
checker is a unit test of the material routine of a mechanics code; a routine that writes the
shear terms with engineering strains is caught.

Results are compared through quantities read off voltage traces: activation times (0 mV upon
first activation in the N-version benchmark of Niederer et al., Phil. Trans. R. Soc. A, 2011),
action potential durations and conduction velocities. The `activation-times` checker recomputes
them from the samples, with the conventions stated in `Englib/Biomedical/ActionPotential.lean`;
in the example, velocities stated with the distance in cm instead of mm are caught.

A simulated activation map is validated against mapping data at the same sites with the RMS
error and Pearson's correlation, the metrics of Pathmanathan and Gray (Front. Physiol., 2018,
Figure 4B); `paired-comparison` decides both exactly. In
`examples/python/cardiac_map_validation.py` (synthetic measurements) a model with its fibres
turned by 90 degrees keeps a correlation of 0.90 but has an RMS error of 30, and is refused.

The grid studies published with these problems (Pathmanathan and Gray, 2014, Tables II and III)
are checked in `examples/python/cardiac_published_studies.py`: on problem M-1D the grid
convergence index covers the true error; for the conduction velocity of a physiological fibre the
three coarsest meshes oscillate, and the checker refuses them.

Without an exact solution, the N-version benchmark of Niederer et al. (Phil. Trans. R. Soc. A,
2011) compares codes on one slab. `niederer-benchmark` checks that a code's set-up is the
benchmark's (the monodomain conductivities, proved to be `527/3950` and `114/6475` S/m, are a
classic slip) and that the grid convergence index of its activation time at P8 is within the
claimed uncertainty.

A mesh study on one patient does not carry over to the next (Galappaththige et al., PLOS
Comput. Biol., 2022): `cohort-convergence` requires every case of a cohort to be within the
bound. In `examples/python/cardiac_cohort_mesh_study.py` the first case alone would accept the
0.5 mm mesh; a border-zone case does not, and the checker says so.

Credibility of patient-specific cardiac models goes further than code verification: solution
verification of the quantities of interest, validation against measurements in the conditions
of use, and uncertainty quantification (FDA, *Assessing the Credibility of Computational
Modeling and Simulation in Medical Device Submissions*, guidance, 2023; Galappaththige et al.,
PLoS Comput. Biol., 2022). Englib's kinds give checked evidence for some of these steps; the
credibility argument, the choice of requirements and the assessment remain the engineers' and
the regulators'. Englib never claims that a device or a model of a patient is safe.

The risk-informed framework of the FDA guidance (2023, after ASME V&V 40) is encoded as far as
the guidance states it: the model risk from model influence and decision consequence (Figure 2,
or the project's grid), and for each credibility factor a goal or an assessed level, with a
rationale whenever it is below the level commensurate with the risk
(`risk-informed-credibility`). Its evidence can be the certificates above. ASME V&V 40-2018
itself is not encoded: Englib does not hold the standard.

Other credibility frameworks have their own scales: NASA-STD-7009B (2024) assesses five
capability and six results factors against thresholds set by the project (`nasa-credibility`).

## Using certificates in a research workflow

* Write certificates from your code: Python producers (`englib_cert`), or the one-file helpers
  for C++, Fortran, Java, Rust and TypeScript (`examples/`).
* Check them on your machine (`scripts/englib-check`), in the container image, or at every commit
  with the GitHub Action (`action.yml`).
* Publish them with the paper or the data set: a reader re-runs the checker, not your code.
* List them as evidence in a credibility assessment (`pcmm`), each with its own report of what
  it does not prove.

## Limits

The checkers trust the values in a certificate: that they are your code's output, for the case
described, is evidence outside the certificate. The grid convergence index estimates an
uncertainty, it does not bound the error. A validation metric depends on the experiments chosen.
A maturity score is a judgement. Englib makes each of these explicit and checks what can be
checked; [the disclaimer](../DISCLAIMER.md) applies.
