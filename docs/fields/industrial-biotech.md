# Industrial biotechnology (3106)

[Back to the overview](../../README.md#what-is-in-englib)

## Try it

*Does an aeration tank keep enough oxygen in the water?* `pip install "englib-cert[check]"`, then:

```python
from fractions import Fraction as F
from englib_cert import aeration_certificate, check

good = aeration_certificate(kla=100, saturation=F(15, 2), uptake=400, minimum=2)
bad = aeration_certificate(kla=100, saturation=F(15, 2), uptake=600, minimum=2)
results = check([good, bad])
for r in results:
    print(r.verdict if r.ok else "REFUSED: " + r.error)
```

Saturation 7.5 mg/L and at least 2 mg/L wanted. With an uptake of 400 the tank keeps it; with 600 the oxygen runs short. The first certificate is accepted; the second is refused, with the reason. See the other
[examples by problem](../examples-by-problem.md).

**With the range of its tests.** Numbers that were measured hold where they were
measured, so the certificate can carry the tests (`with_validity`), and the checker refuses a value
outside them ([what each kind validates](../validation.md)).

```python
from fractions import Fraction as F
from englib_cert import check, with_validity, aeration_certificate

tests = [{"kla": 80, "saturation": 7, "uptake": 300},
         {"kla": 150, "saturation": 8, "uptake": 500}]

good = with_validity(aeration_certificate(kla=100, saturation=F(15, 2), uptake=400, minimum=2), tests)
bad = with_validity(aeration_certificate(kla=200, saturation=F(15, 2), uptake=400, minimum=2), tests)
results = check([good, bad])
for r in results:
    print(r.verdict if r.ok else "REFUSED: " + r.error)
```

The transfer coefficient was measured at 80 to 150 per hour. A tank at 100 is inside the range; a claim at 200 would give more oxygen, but the coefficient was never measured there.

| Module | Contents | Key proved results |
|---|---|---|
| `IndustrialBiotech.Aeration` | oxygen for cells in a fermenter | **the cells get enough oxygen exactly when their demand is below `kLa C*`** |
| `IndustrialBiotech.Biosensor` | binding in an affinity biosensor (Langmuir) | **half the sites are bound when the concentration equals `K_D`** |
| `IndustrialBiotech.ColumnCapacity` | product a column can bind | **a larger column binds more** |
| `IndustrialBiotech.Diafiltration` | solute left after diafiltration | **more diavolumes, less left** |
| `IndustrialBiotech.EnzymeKinetics` | Michaelis–Menten kinetics, competitive inhibition | `v < V_max`, `v(K_m) = V_max / 2`, substrate for a given fraction, **Lineweaver–Burk**, inhibition never increases the rate |
| `IndustrialBiotech.EnzymeStability` | activity left after a time | **earlier, at least as much activity** |
| `IndustrialBiotech.Fermenter` | productivity of batch fermenters | **a shorter turnaround between batches raises the productivity** |
| `IndustrialBiotech.Growth` | growth of cells | logistic curve; **largest harvest** |
| `IndustrialBiotech.Monod` | microbial growth (Monod) | **growth never exceeds `μmax`; half of it at `S = Ks`** |
| `IndustrialBiotech.Nanocarrier` | drug loading of nanocarriers | **the drug content is always below 1** |
| `IndustrialBiotech.PCR` | copies made by PCR | **at full efficiency each cycle doubles the DNA** |
| `IndustrialBiotech.Recovery` | overall yield of a purification train | **the overall yield of a train of steps is at most the yield of any one step** |
| `IndustrialBiotech.Sterilization` | decimal reductions in sterilization | **after `n` decimal reductions `N₀ / 10ⁿ` survive; more reductions, fewer survivors** |
| `IndustrialBiotech.YieldBalance` | biomass from the substrate used | **never more than all the substrate gives** |
