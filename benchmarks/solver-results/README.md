# Which solver results are right?

One small problem, eight programs that solve it, one number from each. One program is right; each of
the others has a single mistake of a kind that people make. All run without a warning and give a smooth
temperature field. The question for each: **is the number it reports within 1 % of the exact answer?**

## The problem

A plate of 10 × 6 cm, 0.2 cm thick, conducts 2 W/(cm K). The short edge `x = 0` is held at the
temperature of its support; the other edges are insulated. A heater puts 20 W evenly into the square
from (6, 2) to (8, 4) cm. The number is the average temperature rise under the heater.

## The result

*Grid study*: three meshes (1, 0.5 and 0.25 cm), the observed order and the grid convergence index
with a safety factor of 1.25; accepted if the order is between 0.5 and 2.5 and the index at most 1 %.
*Englib*: the field in the result file and the problem as specified above go into a `tri-error`
certificate; the checker proves a range that contains the exact answer, whatever the program did. The
number is then compared with that range.

<!-- table -->
| Solver | Its mistake | Reported (K) | Grid study | Proved range (K) | Englib |
|---|---|---|---|---|---|
| right | none | 58.80 | accepted (order 1.83, index 0.18%) | 58.667 to 58.924 | **proved right** (within 1 % for every value of the range) |
| soft-support | the support is a spring of 2 W/(cm K) per cm of edge, meant to be stiff | 60.46 | accepted (order 1.83, index 0.17%) | 58.317 to 59.274 | **proved wrong** (at least 2.0% off) |
| wrong-group | the first centimetre of the plate has the conductivity of another alloy | 60.88 | accepted (order 1.83, index 0.17%) | 58.482 to 59.109 | **proved wrong** (at least 3.0% off) |
| inch-area | the area of the heater was converted from 0.63 square inches | 57.86 | accepted (order 1.83, index 0.18%) | 58.659 to 58.932 | **proved wrong** (at least 1.4% off) |
| typing-error | a typing error makes the plate conduct 10 % less along its width | 59.07 | accepted (order 1.83, index 0.19%) | 58.653 to 58.938 | **proved right** (within 1 % for every value of the range) |
| lost-row | a loop ends one element early: the last row of elements is missing | 61.01 | doubtful (order 1.20, index 3.60%) | 58.61 to 58.98 | **proved wrong** (at least 3.4% off) |
| stopped-early | the iteration stops when one sweep changes no value by more than 0.001 K | 57.65 | doubtful (does not converge steadily) | 58.654 to 58.937 | **proved wrong** (at least 1.7% off) |
| peak-reported | the field is right, but the number reported is the value at the centre | 60.89 | accepted (order 1.78, index 0.04%) | 58.667 to 58.924 | **proved wrong** (at least 3.3% off) |
<!-- /table -->

## How to read it

- A grid study asks whether the mesh is fine enough for the equations *that the program solves*. It is
  not meant to find a wrong material or a wrong boundary condition, and here it does not. Its two
  doubtful results are justified.
- Englib compares with the equations *as specified*, so the kind of mistake does not matter. A bad
  field only makes the range wider; it cannot make it wrong.
- "Proved right" is about this number, not about the program: `typing-error` has a real mistake, whose
  effect on this number is below 1 %.
- What is proved is the range. The last comparison, of the number with the range, is ordinary
  arithmetic in `evaluate.py`. The specification itself has to be read by a person.

## Limits

One linear, steady, plane problem, and one right program: this shows how the method works, it is not a
measure of how often it finds mistakes. The mistakes were chosen by the authors of Englib, who also
wrote the programs (with the help of an AI model). The right program agrees to 8 digits on all three
meshes with scikit-fem (`examples/data/heated_plate_solver.py`), written by others. Results from
other programs and other problems are welcome.

## Run it

```bash
python3 make_results.py         # the programs; needs numpy and scipy
python3 evaluate.py --write     # about 35 s on 8 cores; needs englib-check
```

Your own result: put a `.vtu` file with triangles and the field `rise` into `results/`, add its line
to `results/reported.json`, and run `python3 evaluate.py NAME`.
