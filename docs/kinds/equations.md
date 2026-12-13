# Equations certificates

| `kind` | Claim |
|---|---|
| `"equations"` | a system of equations has exactly one solution in a box, for every value of its parameters |

An `equations` certificate gives several `equations` (formulas as for `robust`, each meaning
`formula = 0`), the names of as many `unknowns`, the `parameters` with their ranges, and the
`pieces`. Unknown `i` is input `i` of the formulas; parameter `j` is input `n + j`, with `n`
unknowns. Schema: [`schemas/equations.schema.json`](../../schemas/equations.schema.json);
definitions: `Englib/Core/Equations/Krawczyk.lean`, `Englib/Cert/Core/Equations/Systems.lean`.

A piece is either one box, `{"box": [[lo, hi], ...], "guess": [...], "inverse": [[...], ...]}`,
or a cut of one parameter range in two, `{"parameter": j, "at": v, "below": <piece>, "above":
<piece>}`. A box gives a range for each unknown, the program's approximate solution `guess`, and
`inverse`, an approximate inverse of the slope matrix at the guess (row `i`, column `j`: how fast
equation `i` changes with unknown `j`). None of these is trusted.

**What it proves**: for every value of the parameters in their ranges, the box of the piece that
holds those values contains exactly one solution of the equations. The checker uses the Krawczyk
test: the step `x − Y F(x)`, with `Y` the inverse, keeps every point of the box inside the box and
brings any two points closer. Then repeating the step settles on exactly one point, and that
point solves the equations. Distances are measured with each unknown in units of the width of its
range, so the units of the unknowns do not matter. A solution outside the boxes is not ruled out.

**Producing one.** The Python helper `equations_certificate` solves the equations by Newton's
method, makes the boxes, checks them, and cuts the parameter ranges of the boxes that fail.
