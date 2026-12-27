# Stress field certificates

| `kind` | Claim |
|---|---|
| `"stress-field"` | the stresses of a finite element result meet a strength criterion at every point, for every combination of the load cases' factors in their ranges |

A `stress-field` certificate holds the stresses that a finite element program computed at many
points, for one or more load cases, with the range of each load case's factor. The checker proves
that **every** combination in the ranges meets the criterion at every point, and says which point
and which factors come closest to the limit.

**The stresses.** `components` names the columns, because programs order them differently: all six
(`xx`, `yy`, `zz`, `xy`, `yz`, `xz`, in any order); or `xx`, `yy`, `zz`, `xy` (plane strain, axial
symmetry); or `xx`, `yy`, `xy` (plane stress, the others are 0). Each entry of `cases` has a `name`, its
`stress` (one row per point) and its `factor`, the least and the greatest value (`[1, 1]` if left
out). Normal stresses are positive in tension; shear components are stresses. For a large
model, `stress` is a NumPy file beside the certificate (see
[arrays in files](../certificate-format.md)): its numbers are read as the exact values of the
binary numbers, and a NaN or an infinity is refused. `ids` gives the number of each point in the
model, for the messages.

**The criterion**, with `σ₁ ≥ σ₂ ≥ σ₃` the principal stresses:

| `criterion` | Fields | Claim |
|---|---|---|
| `"von-mises"` | `limit` | the von Mises stress is at most `limit` (ductile metals) |
| `"tresca"` | `limit` | `σ₁ − σ₃`, twice the greatest shear stress, is at most `limit` (ductile metals, on the safe side of von Mises) |
| `"principal"` | `tension`, `compression`, or one of them | `σ₁` is at most `tension` and `−σ₃` at most `compression` (brittle materials) |
| `"drucker-prager"` | `alpha`, `limit` | `alpha I₁ + √J₂` is at most `limit` (soils, concrete, some polymers), with `I₁ = σ₁ + σ₂ + σ₃` and `J₂` a third of the square of the von Mises stress |

Schema: [`schemas/stress-field.schema.json`](../../schemas/stress-field.schema.json); definitions:
`Englib/Mechanical/Strength/StressField/Defs.lean`,
`Englib/Mechanical/Strength/StressField/Combination.lean` (the criteria over the real numbers),
`Englib/Cert/Mechanical/Strength/StressField.lean`.

**Why the ends of the ranges are enough.** The stress of a combination is the sum of the load
cases, each times its factor. For each criterion the admissible stresses form a convex set: between
two admissible states, every state is admissible (`Crit.holds_mix`). A combination inside the
ranges lies between those at their ends. With many load cases the checker rarely tries all the
ends: it first bounds the stress components over all combinations, and splits a range only where
these bounds do not decide.

**What it proves** (`VerifiedStressField.holds`, and `vonMises_le`, `tresca_le`, `principal_le`,
`le_principal`, `druckerPrager_le`): at every point, for every value of the factors in their ranges
(any real numbers), the criterion holds. The Tresca and principal criteria are stated for the
normal and shear stresses on every plane through the point. All tests are on integers, without
square roots. The peak that is reported is proved too: every point stays within it
(`holds_peak`), and some combination at its point needs it, to a millionth of the limit
(`peak_reached`).

**A refusal is a proof as well** (`Field.exists_not_holds`): it names the worst point, its value,
the factors that give it, and how many points are above the limit.

**What it does not prove**: that the stresses are right. Loads, supports, the mesh, the averaging
at nodes, and sharp corners (where a finer mesh gives ever higher values) are the analyst's. With a
range of factors it supposes that the stresses are proportional to the loads: no contact that
opens, no yielding, no large displacements. The same limits hold at all points: give one
certificate for each material. Fatigue and buckling are other checks.

**Cost.** Linear in the number of points; the points are checked on several cores and the stresses
stay in the file's bytes. Measured with the stresses in `float64` files, six components,
on a shared machine, with one thread: 1 000 000 points and one load case take 17 s of CPU time (28 s
for `principal`) and 126 MB of memory; with four load cases, each with a range, 76 s and 255 MB. With
8 threads the same three take 8.5 s, 8.8 s and 32 s of elapsed time.

**Producer.** `stress_field_certificate` in `python/englib_cert/stress_field.py` (NumPy arrays or
lists; with `directory` it writes the NumPy files). `stress_field_peak` estimates the peak in
floating point from the principal stresses. Example: `examples/python/stress_field.py`.
