# Nanotechnology (4018)

[Back to the overview](../../README.md#what-is-in-englib)

## Try it

*Is each layer of a mirror a quarter wave thick?* `pip install "englib-cert[check]"`, then:

```python
from fractions import Fraction as F
from englib_cert import bragg_certificate, check

W = 1550  # nm
N = [F(145, 100), F(21, 10), F(145, 100), F(21, 10)]

good = bragg_certificate(wavelength=W, index=N, thickness=[F(W) / (4 * n) for n in N])
bad = bragg_certificate(wavelength=W, index=N, thickness=[round(F(W) / (4 * n)) for n in N])
results = check([good, bad])
for r in results:
    print(r.verdict if r.ok else "REFUSED: " + r.error)
```

Four layers for light of 1550 nm. The exact quarter-wave thicknesses are accepted; rounding them to whole nanometres is not. The first certificate is accepted; the second is refused, with the reason. See the other
[examples by problem](../examples-by-problem.md).

| Module | Contents | Key proved results |
|---|---|---|
| `Nanotechnology.AtomicLayer` | cycles of atomic layer deposition | **`⌈t / g⌉` cycles is the fewest that reaches the thickness `t`** |
| `Nanotechnology.Box` | electrons in a tiny box | **half the size, four times the energy** |
| `Nanotechnology.Bragg` | quarter-wave layers of a Bragg mirror | **two quarter-wave layers make half a wave** |
| `Nanotechnology.Cantilever` | tiny vibrating beams | smaller is faster |
| `Nanotechnology.ChipYield` | yield of chips (Poisson defects) | **a die twice as large has the square of the yield** |
| `Nanotechnology.CoulombBlockade` | charging energy of an island | **a smaller island, a higher cost** |
| `Nanotechnology.Deposition` | thickness of a deposited film | **longer, thicker** |
| `Nanotechnology.Landauer` | conductance of a molecular junction (Landauer) | **a junction with `N` channels conducts at most `N G₀`** |
| `Nanotechnology.Laplace` | pressure jump across a curved surface | **smaller, higher pressure** |
| `Nanotechnology.MassSensor` | resonant mass sensors | **the added mass is read exactly from the two frequencies** |
| `Nanotechnology.Scherrer` | crystal size from an X-ray peak (Scherrer) | **a broader peak means smaller crystals** |
| `Nanotechnology.SizeEffects` | particle in a box, nanoparticle surface | levels scale as `1/L²` (**quantum confinement**), gap `3h²/(8mL²)`, sphere `S/V = 3/r` |
| `Nanotechnology.SurfaceArea` | surface area of small particles | **half the particle size, twice the surface per gram** |
| `Nanotechnology.Tunneling` | tunnel current | each step divides the current |
