# Vortex shedding certificates

| `kind` | Claim |
|---|---|
| `"vortex-shedding"` | wind up to a given speed cannot set a cylinder into resonance by shedding vortices, with a margin on the frequency |

Wind of speed `U` past a cylinder of diameter `D` (a chimney, a mast, a cable) sheds vortices at
`f = St U / D`, with the Strouhal number `St` of the shape (`Englib.FluidThermal.Fluid.VortexShedding`).
At the critical speed `fₙ D / St` this is the natural frequency `fₙ` of the structure, and it
can vibrate strongly. The certificate claims that the highest wind speed times a `margin`
(at least 1) stays at most the critical speed; the theorem gives, at every wind speed up to the
highest, `margin × f ≤ fₙ`.

**What it does not prove**: the Strouhal number depends on the shape and on the Reynolds number
(take it from the standard or tests that apply); the lowest natural frequency comes from a model
or a test; higher modes, galloping, buffeting and the vibration amplitude near resonance are not
checked; the wind speed at the height of the structure comes from the applicable standard.

**Inputs refused**: a negative `maxWindSpeed`.

Schema: [`schemas/vortex-shedding.schema.json`](../../schemas/vortex-shedding.schema.json);
authoritative definitions: `Englib/FluidThermal/Fluid/VortexShedding.lean`,
`Englib/Cert/FluidThermal/Fluid/VortexShedding.lean`.

<!-- validity -->
**Range of validity** (`vortex-shedding`). The numbers `strouhal`, `diameter` are measured or fitted. The certificate may carry a `validity` block, the tests that measured them (`with_validity` in Python); the checker then refuses it if one of them lies outside the span of the tests, and `--require-range` refuses a certificate without one. See [what each kind validates](../validation.md).
<!-- /validity -->
