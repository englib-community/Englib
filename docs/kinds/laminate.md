# Laminate certificates

| `kind` | Claim |
|---|---|
| `"laminate"` | no ply of a composite laminate fails at any height, for every combination of forces and moments in their ranges (classical laminate theory) |

A `laminate` certificate gives a stack of thin plies, each stiff and strong along its fibres, and
ranges for the forces and moments on it. The checker finds the stiffness of the laminate (the
matrices A, B and D), the strain and the stress of every ply exactly, and proves that the criterion for
the first failure of a ply holds everywhere.

**The fields.**
- `materials`: for each, a `name`, the moduli `e1` (along the fibres), `e2` (across), `g12` (shear),
  Poisson's ratio `nu12` (contraction across the fibres for a pull along them), and the strengths: `xt`, `xc`
  along the fibres in tension and compression, `yt`, `yc` across them, `s` in shear. All strengths are
  numbers above 0.
- `plies`, from the lower face up: `material`, `thickness`, and `direction`, the cosine and the sine of the
  angle between the fibres and the axis x. Both are fractions, and their squares add up to exactly 1.
  The producer finds such a direction within a billionth of a degree of any angle.
- `forces`: the ranges `[least, greatest]` of `Nx`, `Ny`, `Nxy`, and `moments`: those of `Mx`, `My`, `Mxy`,
  for a unit of width. A moment is the integral of the stress times the height, counted from the middle
  of the laminate upwards. One system of units: with MPa and mm, forces in N/mm and moments in N.
- `criterion`:
  - `"max-stress"`: each stress in the axes of the ply is within its strength;
  - `"tsai-wu"`: `F₁ σ₁ + F₂ σ₂ + F₁₁ σ₁² + F₂₂ σ₂² + F₆₆ τ² + 2 F₁₂ σ₁ σ₂ ≤ 1`, with `F₁ = 1/xt − 1/xc`,
    `F₁₁ = 1/(xt xc)`, the same across the fibres, `F₆₆ = 1/s²`, and the interaction `F₁₂` given for each
    material as `f12`. It must be small enough for the criterion to bound every stress
    (`f12² xt xc yt yc < 1`).

**What it proves**
- `VerifiedLaminate.holds`: for all forces and moments in their ranges, for the deformation in balance
  with them, the stress of every ply meets the criterion at every height of the ply. Balance is stated
  with the integrals of the stress over the thickness (`Laminate.Balanced`), and `Laminate.loads_eq`
  proves that they are the sums with A, B and D.
- `VerifiedLaminate.exists_unique_balanced`: each load has exactly one such deformation.

The checker looks at the two faces of each ply and the ends of each range. This is enough because
the stress is linear in the height and in the loads, and the admissible stresses of both criteria
form a convex set (`Laminate.Crit.holds_mix`).

**What it does not prove**: that the laminate is safe. The plies are thin, perfectly bonded, linear and
elastic. Stresses from cure, temperature and moisture are left out, and they can be large in
laminates; so are free edges, holes, impact, peeling between plies, buckling and fatigue. The first
failure of a ply is not the failure of the laminate, which is often later.

**References.** A. T. Nettles, *Basic Mechanics of Laminated Composite Plates*, NASA RP-1351, 1994
([free PDF](https://ntrs.nasa.gov/api/citations/19950009349/downloads/19950009349.pdf)); D. Roylance,
*Laminated composite plates*, MIT course 3.11, 2000
([free PDF](https://web.mit.edu/course/3/3.11/www/modules/laminates.pdf)); for the Tsai–Wu
criterion F. Roode, *Strength criteria for composite materials*, NASA TM-77001
([free PDF](https://ntrs.nasa.gov/api/citations/19830015090/downloads/19830015090.pdf)).

Schema: [`schemas/laminate.schema.json`](../../schemas/laminate.schema.json); definitions:
`Englib/Materials/Laminate/Defs.lean`, `Englib/Materials/Laminate.lean`,
`Englib/Cert/Materials/Laminate.lean`.

**Cost.** Linear in the number of plies, times 2 for each load with a range. Measured
with all six loads in ranges: 8 plies take 0.3 s of CPU time, 64 plies 2 s (6 s with eight different
angles), 256 plies 8 s, with 26 MB of memory.

**Producer.** `laminate_certificate` in `python/englib_cert/laminate.py` (angles in degrees);
`laminate_stiffness` and `laminate_peak` do the usual calculation in floating point. Example:
`examples/python/laminate.py`.
