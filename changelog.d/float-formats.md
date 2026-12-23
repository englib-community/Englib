- IEEE 754 review: the definitions of `Englib.Core.Float` were checked against the text of
  IEEE 754-2019 (clauses 3.3, 3.6, 4.3, 5.1, 5.4.1, 7.4 and 7.5), and the docstrings now cite
  them without a "to be reviewed" note.
- `float-error-bound` covers more of the arithmetic engineering programs run on:
  - formats `binary128` and `binary64Extended` (the least extended format of `binary64`,
    clause 3.7, as the x87 registers);
  - the field `intermediate`: every operation rounds first in a wider register or accumulator,
    then is stored or not (double rounding, `Fmt.twice`, `Float.rounds_twice`);
  - the field `subnormals: "flush"`: subnormal results flushed to zero, as on DSPs, GPUs and
    code compiled with fast-math options (`Fmt.flush`, `Float.rounds_flush`);
  - `Float.rounds_binary_mono`: a wider format meets the error model of a narrower one.
  The Python producer takes `intermediate` and `subnormals` arguments.
