# Biomedical engineering (4003)

[Back to the overview](../../README.md#what-is-in-englib)

## Try it

*Do repeated doses keep the drug between its limits?* `pip install "englib-cert[check]"`, then:

```python
from fractions import Fraction as F
from englib_cert import check, dosing_certificate

good = dosing_certificate(dose=10, keep_low=F(2, 5), keep_high=F(3, 5), after=3, low=6, high=25)
bad = dosing_certificate(dose=12, keep_low=F(2, 5), keep_high=F(3, 5), after=3, low=6, high=25)
results = check([good, bad])
for r in results:
    print(r.verdict if r.ok else "REFUSED: " + r.error)
```

A dose of 10 mg/L, with 40 % to 60 % left when the next dose comes, stays between 6 and 25 mg/L. A dose of 12 goes above the upper limit. The first certificate is accepted; the second is refused, with the reason. See the other
[examples by problem](../examples-by-problem.md).

**With the range of its tests.** Numbers that were measured hold where they were
measured, so the certificate can carry the tests (`with_validity`), and the checker refuses a value
outside them ([what each kind validates](../validation.md)).

```python
from fractions import Fraction as F
from englib_cert import check, with_validity, dosing_certificate

tests = [{"dose": 8, "keepLow": F(35, 100), "keepHigh": F(55, 100)},
         {"dose": 11, "keepLow": F(45, 100), "keepHigh": F(65, 100)}]

good = with_validity(dosing_certificate(dose=10, keep_low=F(2, 5), keep_high=F(3, 5), after=3, low=6, high=25), tests)
bad = with_validity(dosing_certificate(dose=10, keep_low=F(1, 2), keep_high=F(3, 5), after=3, low=6, high=25), tests)
results = check([good, bad])
for r in results:
    print(r.verdict if r.ok else "REFUSED: " + r.error)
```

The fractions that stay in the body were measured on patients, with doses of 8 to 11 mg/L. The first plan is inside the range. The second counts on 50 % being left at the trough, more than any test measured.

| Module | Contents | Key proved results |
|---|---|---|
| `Biomedical.ActionPotential` | activation time, action potential duration and conduction velocity from traces | **each is the first crossing of the interpolated trace**; velocity within tolerance |
| `Biomedical.Biomechanics` | forces in the body | muscle and joint |
| `Biomedical.Bioprinting` | pressure and cell shear in a bioprinter needle | **half the needle radius: 16 times the pressure, 8 times the shear on the cells** |
| `Biomedical.BloodFlow` | blood flow | **best radius of a vessel**; pressure between beats |
| `Biomedical.CardiacTestProblems` | FDA cardiac electrophysiology test problems (monodomain and bidomain, 1D to 3D) | **the published exact solutions satisfy the equations, proved in any dimension**, with bath too |
| `Biomedical.Dilution` | blood flow by indicator dilution | **the flow times the area under the curve gives back the dose** |
| `Biomedical.Dosing` | check of repeated doses | peaks and troughs within limits |
| `Biomedical.Guccione` | the Guccione law of passive myocardium (cardiac mechanics benchmark) | **its stress is `C e^Q B_ij E_ij`**, bounded with rationals; closed-form uniaxial fibre stretch of an incompressible block, with active tension |
| `Biomedical.HeartRate` | heart rate from the beat intervals | **the mean of the rates is at least the rate of the mean interval** |
| `Biomedical.Imaging` | X-rays, ultrasound, tracers | best matching layer; two energies separate two materials |
| `Biomedical.Infusion` | setting an infusion pump | **the pump rate found gives exactly the prescribed dose** |
| `Biomedical.Mechanostat` | bone adapting to its strain (mechanostat) | **more strain never moves bone to a lower zone** |
| `Biomedical.NiedererBenchmark` | the N-version cardiac electrophysiology benchmark of Niederer et al. 2011: slab, stimulus, `χ`, `C_m`, monodomain conductivities, space and time steps, points `P1` and `P8` | **the monodomain conductivities `527/3950` and `114/6475` S m⁻¹, below their parts; the `P1`–`P8` line of `√458 ≈ 21.4` mm** |
| `Biomedical.Pharmacokinetics` | repeated intravenous dosing, first-order elimination (not medical advice) | peaks increase and stay below the **steady-state peak** `d / (1 − r)` |
| `Biomedical.Ramp` | shortest wheelchair ramp | **the ramp is gentle enough exactly when it is at least `rise / slope` long** |
| `Biomedical.ScaffoldOxygen` | oxygen inside a tissue scaffold | **cells deep in the scaffold get oxygen exactly when `L² ≤ 2 D C₀ / Q`** |
| `Biomedical.StrengthDuration` | nerve stimulation pulses | **at the chronaxie the current is twice the rheobase**; longer pulses need less current |
| `Biomedical.StressShielding` | implants that take load from the bone | **a stiffer implant takes more of the load** (stress shielding) |
