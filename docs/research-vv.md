# Englib for research simulation: verification and validation

Research codes in computational fluid dynamics, multiphysics, machine learning and computational
physiology produce numbers that others build on: a paper, a design decision, a regulatory
submission. Verification and validation (V&V) is how such numbers earn trust (Oberkampf and Roy,
*Verification and Validation in Scientific Computing*, Cambridge University Press, 2010):

* **code verification**: the code solves its equations correctly;
* **solution verification**: the numerical error of one result is estimated;
* **validation**: the equations describe reality well enough, compared with experiments;
* **uncertainty quantification**: what the inputs we do not know do to the result.

Englib turns each step into a certificate: a JSON file that your code writes, with exact
fractions, and that a Lean checker accepts with a proof or refuses with a reason. The code that
produced the numbers is never trusted, and the checker's rules are cited and versioned. A
certificate can go with a paper, run in continuous integration at every commit, or be part of the
evidence of a credibility assessment.

Slides on this page's subject: [text version](https://englib-community.github.io/Englib/slides/research-vv.html)
and [PDF](https://englib-community.github.io/Englib/slides/research-vv.pdf).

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
| Solution verification | How large is the discretization error of a result (Roache's grid convergence index)? | [`grid-convergence`](kinds/grid-convergence.md) | `examples/python/mesh_study.py`, `cardiac_published_studies.py` |
| Solution verification | Is a solver's answer to `K u = f`, or an ODE trajectory, within a proved distance of the exact one? | [`linear-system`](kinds/linear-system.md), [`sparse-system`](kinds/sparse-system.md), [`trajectory`](kinds/trajectory.md) | [examples by problem](examples-by-problem.md) |
| Stability | Does an explicit step keep the solution bounded (CFL)? | [`upwind-courant`](kinds/upwind-courant.md) | |
| Validation | How far are the model's predictions from measured data? | [`area-metric`](kinds/area-metric.md) | `examples/python/cardiac_verification.py` |
| Validation | Is the model error, seen through one experiment with its uncertainties, within a bound (ASME V&V 20)? | [`validation-comparison`](kinds/validation-comparison.md) | `examples/python/validation_comparison.py` |
| Validation | Does a simulated map (activation times, APD) agree with the measured one at the same sites, by RMS error and correlation? | [`paired-comparison`](kinds/paired-comparison.md) | `examples/python/cardiac_map_validation.py` |
| Uncertainty | How uncertain is a result computed from measured inputs? | [`measurement-uncertainty`](kinds/measurement-uncertainty.md) | |
| Machine learning | Does a neural network surrogate stay within bounds for every input of a range, inside its training range? | [`relu-bounds`](kinds/relu-bounds.md) | `examples/python/surrogate_bounds.py` |
| Credibility | Is each element of the effort as mature as the project requires? | [`pcmm`](kinds/pcmm.md) | `examples/python/cardiac_verification.py` |
| Credibility | Does each factor of a NASA-STD-7009B assessment reach its threshold? | [`nasa-credibility`](kinds/nasa-credibility.md) | `examples/python/validation_comparison.py` |
| Credibility | Is a credibility plan consistent with its model risk (FDA 2023 guidance, after ASME V&V 40)? | [`risk-informed-credibility`](kinds/risk-informed-credibility.md) | `examples/python/cardiac_credibility_plan.py` |

Every model in Englib that was validated against tests also refuses to be used outside their
range (`Core.Validity`): the same principle applies to a network and its training data.

## Computational fluid dynamics and multiphysics

A typical study runs the same case on three or four meshes refined by a constant factor. The
`grid-convergence` checker applies the rule of Oberkampf and Roy (2010), Table 8.1: it decides
whether the observed order agrees with the formal one, picks the factor of safety (1.25 or 3)
and checks that your stated numerical uncertainty is at least the grid convergence index,
exactly, with the real logarithm and power of the formulas proved in Lean. Oscillating results
are refused, because no order can be observed. The same holds for any coupled problem: the
certificate is about one scalar result and its meshes, whatever the physics.

To compare with an experiment, `validation-comparison` follows ASME V&V 20-2009 as quoted by
Roache (2017): the comparison error `E = S − D`, the validation uncertainty from the numerical
(for example the GCI), input and experimental uncertainties, and the bound `U_val + |E|` on the
model error. When `U_val` alone exceeds the requirement, the report says the experiment, not
the model, is the problem.

For code verification, the method of manufactured solutions or an exact solution gives the
errors; `order-of-accuracy` checks the observed order on the two finest meshes and reminds you
that four meshes are recommended.

## Machine learning surrogates

A ReLU network is a piecewise linear function; with its weights as stored (floats are exact
binary fractions), interval propagation bounds its outputs over a box of inputs. `relu-bounds`
checks a claimed output range, after splitting the box into cells if needed, and refuses a box
outside the range of the training inputs. It is a statement about the network, not about how
good a model it is: for that, compare its predictions with data (`area-metric`). Floating-point
inference rounds, so leave a margin; other activation functions are not covered yet.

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
