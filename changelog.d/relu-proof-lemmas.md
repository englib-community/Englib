- `relu-proof`: lemmas (a bound on a variable proved by Farkas multipliers, then used in the
  subtree, bounds learned during the search) and splits on any variable at any value (an input of the
  box, or a neuron's phases). The Python producer writes lemmas with `lemmas="root"` or `"all"`
  and solves its linear programs with HiGHS when SciPy is installed.
